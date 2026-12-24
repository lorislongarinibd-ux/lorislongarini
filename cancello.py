#!/usr/bin/env python3
"""Publication gate for this site. Public on purpose: it holds no secret, only two public keys passed by the workflow.

The site goes online only from the workflow that runs this file. Two steps:
1. CONTENT. Every file must match the fingerprint in `ricevuta.json`, the receipt must carry two valid Ed25519 signatures made
   by two separate programs, and the edition must not go back.
2. NUMBERS (--copia). Another program has written today's numbers in a copy. This one does not trust it and looks at the result:
   only numbers, their dates and the parts that depend on them may differ from the signed content, everything else must be the
   same byte for byte, and every live number must be the one in an edition signed by its engine.
Anything missing, extra, late or unclear: exit 1, nothing is published, the previous edition stays online.

  cancello.py --sito S --chiavi NUCLEO,SECONDO --cartella site [--vivo https://S/] [--uscita OUT]
              [--copia COPY --vetrina https://… --motori '{"liquidor":"<base64>","concordgrid":""}']

Python 3.8 or later, standard library only.
"""
import argparse
import base64
import calendar
import hashlib
import html
import json
import os
import re
import sys
import time
import urllib.error
import urllib.request

RICEVUTA = "ricevuta.json"
ZERO = "0" * 64
NOME = re.compile(r"[A-Za-z0-9][A-Za-z0-9._-]*(?:/[A-Za-z0-9][A-Za-z0-9._-]*)*\Z")
ESA = re.compile(r"[0-9a-f]{64}\Z")
TIPI = (".html", ".css", ".js", ".mjs", ".json", ".xml", ".txt", ".svg", ".png", ".jpg", ".jpeg", ".webp", ".woff2", ".wasm", ".pdf", ".ico", ".webmanifest")
VECCHIA = 3 * 24 * 3600  # a new edition must go online within three days from its signatures


class No(Exception):
    pass


# ---------------------------------------------------------------- Ed25519 verification (RFC 8032), nothing else
P = 2**255 - 19
L = 2**252 + 27742317777372353535851937790883648493
D = -121665 * pow(121666, P - 2, P) % P
RAD = pow(2, (P - 1) // 4, P)


def _add(p, q):
    a, b = (p[1] - p[0]) * (q[1] - q[0]) % P, (p[1] + p[0]) * (q[1] + q[0]) % P
    c, d = 2 * p[3] * q[3] * D % P, 2 * p[2] * q[2] % P
    e, f, g, h = b - a, d - c, d + c, b + a
    return e * f % P, g * h % P, f * g % P, e * h % P


def _mul(s, p):
    q = (0, 1, 1, 0)
    while s > 0:
        if s & 1:
            q = _add(q, p)
        p = _add(p, p)
        s >>= 1
    return q


def _point(b):
    y = int.from_bytes(b, "little")
    sign, y = y >> 255, y & ((1 << 255) - 1)
    if y >= P:
        return None
    x2 = (y * y - 1) * pow(D * y * y + 1, P - 2, P) % P
    if x2 == 0:
        return None if sign else (0, y, 1, 0)
    x = pow(x2, (P + 3) // 8, P)
    if (x * x - x2) % P:
        x = x * RAD % P
    if (x * x - x2) % P:
        return None
    if x & 1 != sign:
        x = P - x
    return x, y, 1, x * y % P


BASE = _point((4 * pow(5, P - 2, P) % P).to_bytes(32, "little"))


def firma_buona(chiave, messaggio, firma):
    if len(chiave) != 32 or len(firma) != 64:
        return False
    a, r, s = _point(chiave), _point(firma[:32]), int.from_bytes(firma[32:], "little")
    if a is None or r is None or s >= L:
        return False
    if _mul(8, a)[0] % P == 0:  # small-order key: would accept forgeries
        return False
    h = int.from_bytes(hashlib.sha512(firma[:32] + chiave + messaggio).digest(), "little") % L
    x, y = _mul(s, BASE), _add(r, _mul(h, a))
    return (x[0] * y[2] - y[0] * x[2]) % P == 0 and (x[1] * y[2] - y[1] * x[2]) % P == 0


# ---------------------------------------------------------------- the receipt
def canonico(x):
    return json.dumps(x, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("ascii")


def sha(b):
    return hashlib.sha256(b).hexdigest()


def leggi_ricevuta(b, sito, chiavi):
    """Only the exact bytes the signer would write are accepted: no extra field, no duplicate key, no space."""
    try:
        r = json.loads(b.decode("ascii"))
        uguale = canonico(r) == b
    except (ValueError, RecursionError):
        raise No("the receipt cannot be read")
    if not uguale or not isinstance(r, dict) or set(r) != {"edizione", "file", "firme", "precedente", "quando", "sito", "tipo", "v"}:
        raise No("the receipt is not in its only valid form")
    if r["v"] != 1 or isinstance(r["v"], bool) or r["tipo"] != "pubblica" or r["sito"] != sito:
        raise No("the receipt is for something else")
    if type(r["edizione"]) is not int or r["edizione"] < 1:
        raise No("the edition is not a number")
    if not isinstance(r["precedente"], str) or not ESA.match(r["precedente"]) or not isinstance(r["quando"], str):
        raise No("the receipt has a wrong field")
    if not isinstance(r["file"], dict) or not r["file"] or not all(isinstance(h, str) and ESA.match(h) and NOME.match(n) and ".." not in n and n != RICEVUTA for n, h in r["file"].items()):
        raise No("the list of files is wrong")
    firme = r["firme"]
    if not isinstance(firme, dict) or set(firme) != {"nucleo", "secondo"}:
        raise No("two signatures are needed")
    corpo = b"cancello-v1\n" + canonico({k: v for k, v in r.items() if k != "firme"})
    for n in ("nucleo", "secondo"):
        try:
            f = base64.b64decode(firme[n], validate=True)
        except (ValueError, TypeError):
            raise No("signature '%s' cannot be read" % n)
        if not firma_buona(chiavi[n], corpo, f):
            raise No("signature '%s' is not valid" % n)
    return r


def leggi_chiavi(s):
    p = s.split(",")
    if len(p) != 2 or not all(ESA.match(x) for x in p) or p[0] == p[1]:
        raise No("two different public keys are needed")
    return {"nucleo": bytes.fromhex(p[0]), "secondo": bytes.fromhex(p[1])}


# ---------------------------------------------------------------- the folder
def leggi_cartella(dove):
    """Every file is read once: what is checked is what is written out."""
    out = {}
    if not os.path.isdir(dove) or os.path.islink(dove):
        raise No("the folder is missing")
    for base, cartelle, nomi in os.walk(dove, followlinks=False):
        for n in cartelle + nomi:
            v = os.path.join(base, n)
            r = os.path.relpath(v, dove).replace(os.sep, "/")
            if os.path.islink(v) or not (os.path.isdir(v) or os.path.isfile(v)) or not NOME.match(r) or ".." in r:
                raise No("not an ordinary file: " + r.encode("ascii", "replace").decode())
            if n in nomi:
                if os.path.getsize(v) > 24 << 20:
                    raise No("too large: " + r)
                with open(v, "rb") as f:
                    out[r] = f.read()
        if len(out) > 5000:
            raise No("too many files")
    return out


def controlla_file(file, r):
    trovati = {n: sha(b) for n, b in file.items() if n != RICEVUTA}
    for n in sorted(set(trovati) | set(r["file"])):
        if n not in r["file"]:
            raise No("this file is not in the receipt: " + n)
        if n not in trovati:
            raise No("this file is missing: " + n)
        if trovati[n] != r["file"][n]:
            raise No("this file is not the approved one: " + n)
        if not n.lower().endswith(TIPI) and n not in ("CNAME", ".nojekyll"):
            raise No("this kind of file is not published: " + n)
    if "index.html" not in trovati:
        raise No("index.html is missing")


# ---------------------------------------------------------------- numbers: where they sit, and nothing else
NUMERI, SCENE = "numeri/numeri.json", "numeri/scene.json"
VIVE = {"liquidor": "regole strategie_scritte scartate osservate in_prova ammesse".split(),
        "concordgrid": "numero_del_giorno numero_da numero_a numero_di_partenza sfide_vinte sfide_perse tornate_indietro compiti_utili".split()}
DERIVATE = {"liquidor.grano", "liquidor.punto", "liquidor.regole_milioni"}
MESI = "January February March April May June July August September October November December".split()
CELLA = re.compile(r'(<[a-z][^<>]*\sdata-(n|al)="([\w.]+)"[^<>]*>)([^<]*)(?=<)', re.A)
SE = re.compile(r'(<[a-z][^<>]*\sdata-se="([\w.]+[=>][\d.]+)")( hidden)?(?=[^<>]*>)', re.A)
FATTI = re.compile(r'<script type="application/json" id="fatti">(.*?)</script>', re.S)
STRINGA = re.compile(r'"(?:[^"\\\x00-\x1f]|\\.)*"')
ALTRO = re.compile(r'-?(?:0|[1-9]\d*)(?:\.\d+)?(?:[eE][+-]?\d+)?|true|false|null', re.A)
GIORNO = re.compile(r"20\d\d-(?:0[1-9]|1[0-2])-(?:0[1-9]|[12]\d|3[01])\Z", re.A)


def valori(s):
    """Where every value of a JSON text begins and ends: {path: (start, end, start of its key)}."""
    out = {}

    def salta(i):
        while i < len(s) and s[i] in " \n\r\t":
            i += 1
        return i

    def giro(i, via, chiave):
        i = salta(i)
        if len(via) > 40 or i >= len(s):
            raise No("the data cannot be read")
        da = i
        if s[i] in "{[":
            fine, quadra, n = ("}", False, 0) if s[i] == "{" else ("]", True, 0)
            i = salta(i + 1)
            while i < len(s) and s[i] != fine:
                if n:
                    if s[i] != ",":
                        raise No("the data cannot be read")
                    i = salta(i + 1)
                k, nome = i, str(n)
                if not quadra:
                    m = STRINGA.match(s, i)
                    if not m:
                        raise No("the data cannot be read")
                    nome, i = json.loads(m[0]), salta(m.end())
                    if s[i : i + 1] != ":":
                        raise No("the data cannot be read")
                    i += 1
                if via + (nome,) in out:
                    raise No("the same name twice in the data")
                i = salta(giro(i, via + (nome,), k))
                n += 1
            if i >= len(s):
                raise No("the data cannot be read")
            i += 1
        else:
            m = STRINGA.match(s, i) or ALTRO.match(s, i)
            if not m:
                raise No("the data cannot be read")
            i = m.end()
        out[via] = (da, i, chiave)
        return i

    if salta(giro(0, (), 0)) != len(s):
        raise No("the data cannot be read")
    return out


def copri(s, tratti):
    """The text with some stretches replaced by {}."""
    out, qui = [], 0
    for da, a in sorted(tratti):
        if da < qui:
            raise No("two numbers in the same place")
        out += [s[qui:da], "{}"]
        qui = a
    return "".join(out) + s[qui:]


def scheletro(s, scena):
    """A page without its numbers. Two pages with the same skeleton say the same words. Returns it with what was taken out."""
    presi, tratti = [], []
    for m in CELLA.finditer(s):
        d = re.search(r'\sdata-d="(\d)"', m[1], re.A)
        presi.append((m[2], m[3], m[4], int(d[1]) if d else None))
        tratti.append(m.span(4))
    for m in SE.finditer(s):
        presi.append(("se", m[2], m[3] or "", None))
        tratti.append(m.span(3) if m[3] else (m.end(1), m.end(1)))
    if scena.get("scene"):
        f = FATTI.findall(s)
        if len(f) != 1:
            raise No("a page without its data")
        m = FATTI.search(s)
        v = valori(m[1])
        for k, t in scena["scene"].items():
            via = tuple(k.split("."))
            if via not in v:
                raise No("a number of the scene has no place: " + k)
            da, a, _ = v[via]
            presi.append(("scena", t, json.loads(m[1][da:a].replace("<\\/", "</")), None))
            tratti.append((m.start(1) + da, m.start(1) + a))
    for k, t in scena.get("meta", {}).items():
        f = list(re.finditer(r'<meta (?:name|property)="%s" content="([^"]*)"' % re.escape(k), s))
        if len(f) != 1:
            raise No("a description is missing: " + k)
        presi.append(("meta", t, f[0][1], None))
        tratti.append(f[0].span(1))
    return copri(s, tratti), presi


def scheletro_numeri(s):
    """numeri.json without the values, the dates, the curves and the marks of the editions."""
    v = valori(s)
    tratti = [x[:2] for via, x in v.items() if len(via) == 3 and via[0] == "n" and via[2] in ("x", "al")]
    t, via = s, []
    for k in ("serie", "edizioni"):
        if (k,) in v:
            _, a, chiave = v[(k,)]
            p = s.rfind(",", 0, chiave)
            if p < 0 or s[p + 1 : chiave].strip():
                raise No("numeri.json is not in its usual form")
            via.append((p, a))
    if any(da <= x < a for da, a in via for x, _ in tratti):
        raise No("numeri.json is not in its usual form")
    out, qui = [], 0
    for da, a, nuovo in sorted([(x, y, "{}") for x, y in tratti] + [(x, y, "") for x, y in via]):
        out += [t[qui:da], nuovo]
        qui = a
    return "".join(out) + t[qui:]


def data_lunga(al):
    if not isinstance(al, str) or not GIORNO.match(al):
        raise No("a date that is not a date")
    a, m, g = al.split("-")
    return "%d %s %s" % (int(g), MESI[int(m) - 1], a)


def numero(v):
    x = v.get("x")
    if isinstance(x, bool) or not isinstance(x, (int, float)) or not -1e15 < x < 1e15:
        raise No("a value that is not a number")
    return x


def scritto(v, dec=None):
    d = v.get("dec", 0) if dec is None else dec
    if type(d) is not int or not 0 <= d <= 9:
        raise No("the decimals are wrong")
    return format(numero(v), ",.%df" % d)


def voce(n, k):
    if k not in n:
        raise No("a number without a source: " + k)
    return n[k]


def vera(c, n):
    m = re.match(r"([\w.]+)([=>])([\d.]+)\Z", c, re.A)
    if not m:
        raise No("a condition I cannot read")
    x = numero(voce(n, m[1]))
    return x == float(m[3]) if m[2] == "=" else x > float(m[3])


def frase(t, n, serie):
    """What a template must say with these numbers."""
    def segno(m):
        c = m[1]
        if c.startswith("?"):
            cond, _, testo = c[1:].partition("|")
            return testo if vera(cond, n) else ""
        return data_lunga(voce(n, c[3:])["al"]) if c.startswith("al:") else scritto(voce(n, c))

    if t.startswith("@"):
        return serie.get(t[1:])
    if t.startswith("#"):
        v = voce(n, t[1:])
        return float(scritto(v).replace(",", ""))
    return re.sub("\u27e6([^\u27e7]*)\u27e7", segno, t)


def controlla_pagina(nome, presi, d):
    """Every number of the page is the one in numeri.json, written the way it must be written."""
    n, serie = d["n"], d.get("serie", {})
    for tipo, chiave, trovato, dec in presi:
        if tipo == "n":
            atteso = scritto(voce(n, chiave), dec)
        elif tipo == "al":
            atteso = data_lunga(voce(n, chiave)["al"])
        elif tipo == "se":
            atteso = "" if vera(chiave, n) else " hidden"
        else:
            atteso = frase(chiave, n, serie)
            if tipo == "meta":
                atteso = html.escape(atteso)
        if isinstance(trovato, bool) or type(atteso) is str and type(trovato) is not str or atteso != trovato:
            raise No("%s: this number is not the one in numeri.json (%s)" % (nome, chiave[:60]))


def leggi_numeri(b):
    try:
        s = b.decode("utf-8")
        d = json.loads(s)
        if json.dumps(d, ensure_ascii=False, indent=0) + "\n" != s or not isinstance(d["n"], dict) or not all(isinstance(v, dict) for v in d["n"].values()):
            raise ValueError
    except (ValueError, KeyError, TypeError, RecursionError):
        raise No("numeri.json is not in its usual form")
    valori(s)  # no name written twice
    return s, d


def controlla_numeri(file):
    """The numbers of a folder agree with each other: pages, scenes, descriptions and numeri.json."""
    pagine = {n: b.decode("utf-8") for n, b in file.items() if n.endswith(".html")}
    if NUMERI not in file:
        for n, s in pagine.items():
            if any(m[3].count(".") for m in CELLA.finditer(s)) or SE.search(s):
                raise No("%s has numbers but %s is missing" % (n, NUMERI))
        return None, {}, {}
    testo, d = leggi_numeri(file[NUMERI])
    try:
        scene = json.loads(file[SCENE].decode("utf-8")) if SCENE in file else {}
        if not isinstance(scene, dict) or not all(isinstance(v, dict) for v in scene.values()):
            raise ValueError
    except ValueError:
        raise No("scene.json cannot be read")
    fuori = {}
    for n, s in pagine.items():
        sc = scene.get(n, {})
        for k, x in sc.get("valid_if", {}).items():
            if numero(voce(d["n"], k)) != x:
                raise No("%s: its words hold only while %s is %s" % (n, k, x))
        fuori[n], presi = scheletro(s, sc)
        controlla_pagina(n, presi, d)
    return d, fuori, {NUMERI: scheletro_numeri(testo)}


def controlla_copia(file, copia, vetrina, motori, vivo):
    """The copy with today's numbers against the signed content. vivo: numeri.json as it is online now, {} if there is none."""
    if set(file) != set(copia):
        raise No("the copy has different files: " + ", ".join(sorted(set(file) ^ set(copia)))[:200])
    prima, sc1, n1 = controlla_numeri(file)
    dopo, sc2, n2 = controlla_numeri(copia)
    for n in sorted(file):
        if file[n] == copia[n]:
            continue
        if n in sc1 and sc1[n] == sc2[n] or n == NUMERI and n1 == n2:
            continue
        raise No("the copy changes more than its numbers: " + n)
    if prima is None:
        return 0
    segni0, segni1, segni = vivo.get("edizioni", {}), prima.get("edizioni", {}), dopo.get("edizioni", {})
    if not isinstance(segni, dict) or not set(segni) <= set(VIVE):
        raise No("the marks of the editions are wrong")
    firmati = {}
    for m, e in segni.items():
        if not isinstance(e, dict) or set(e) != {"edizione", "impronta"} or type(e["edizione"]) is not int or not isinstance(e["impronta"], str) or not ESA.match(e["impronta"]):
            raise No("the marks of the editions are wrong")
        for altri in (segni1, segni0):
            a = altri.get(m)
            if a and (a["edizione"] > e["edizione"] or a["edizione"] == e["edizione"] and a["impronta"] != e["impronta"]):
                raise No("the numbers of %s would go back" % m)
        online = {k: (v["x"], v["al"]) for k, v in vivo.get("n", {}).items() if k.partition(".")[0] == m}
        if segni0.get(m) == e and all(online.get(k) in (None, (v["x"], v["al"])) for k, v in dopo["n"].items() if k.partition(".")[0] == m and k.partition(".")[2] in VIVE[m]):
            firmati[m] = {**online, "curva": vivo.get("serie", {}).get("concordgrid.curva")}  # these numbers are online already
        elif segni1.get(m) != e:
            firmati[m] = edizione(vetrina, m, motori.get(m, ""), e["impronta"], e["edizione"])
    if set(segni1) - set(segni):
        raise No("the marks of the editions are wrong")
    cambiate, regole = 0, dopo["n"].get("liquidor.regole")
    for k, v in dopo["n"].items():
        u = prima["n"][k]
        m, _, nome = k.partition(".")
        if m in firmati and nome in VIVE.get(m, ()):
            q = firmati[m].get(k)
            if q is None and (v["x"], v["al"]) != (u["x"], u["al"]) or q is not None and (type(v["x"]) is not type(q[0]) or (v["x"], v["al"]) != q):
                raise No("%s is not the number its engine has signed" % k)
        elif k in DERIVATE and regole:
            r = regole["x"]
            if type(v["x"]) is not int or not 0 < v["x"] <= max(1, r) or v["al"] != regole["al"] or nome == "regole_milioni" and v["x"] != r // 10**6:
                raise No("%s does not follow from its number" % k)
        elif (v["x"], v["al"]) != (u["x"], u["al"]) or type(v["x"]) is not type(u["x"]):
            raise No("%s changed, but no engine has signed it" % k)
        cambiate += (v["x"], v["al"]) != (u["x"], u["al"])
    for k, c in dopo.get("serie", {}).items():
        if c == prima.get("serie", {}).get(k):
            continue
        firmata = firmati.get("concordgrid", {}).get("curva")
        g = dopo["n"].get("concordgrid.numero_del_giorno")
        ultimo = [[g["al"], g["x"]]] if g else []
        vecchia = prima.get("serie", {}).get(k, [])
        if k != "concordgrid.curva" or c not in (firmata, [p for p in vecchia if ultimo and p[0] < ultimo[0][0]] + ultimo, [p for p in firmata or [] if ultimo and p[0] < ultimo[0][0]] + ultimo):
            raise No("a curve changed, but no engine has signed it: " + k)
    return cambiate


def edizione(vetrina, motore, chiave, impronta, quale):
    """The edition with that fingerprint, read again from its source and checked with the public key of its engine."""
    try:
        k = base64.b64decode(chiave, validate=True)
    except ValueError:
        k = b""
    if len(k) != 32:
        raise No("I do not have the public key of " + motore)
    stato, b = scarica(vetrina + "?motore=%s&storia=1" % motore)
    try:
        tutte = json.loads(b.decode("utf-8")) if stato == 200 else []
        for e in tutte:
            if sha(json.dumps(e, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode("utf-8")) != impronta:
                continue
            corpo = json.dumps({x: y for x, y in e.items() if x != "firma"}, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode("utf-8")
            if e["motore"] != motore or e["edizione"] != quale or e["v"] != 1 or not firma_buona(k, corpo, base64.b64decode(e["firma"], validate=True)):
                break
            n = {x: (y["x"], y["al"]) for x, y in e["n"].items()}
            g = e["n"].get(motore + ".numero_del_giorno", {})
            if "da" in g:
                n[motore + ".numero_da"], n[motore + ".numero_a"] = (g["da"], g["al"]), (g["a"], g["al"])
            if e.get("curva"):
                n["curva"] = e["curva"]
            return n
    except (ValueError, KeyError, TypeError, AttributeError):
        pass
    raise No("the numbers of %s are not in an edition signed by its engine" % motore)


# ---------------------------------------------------------------- what is online now
def scarica(url):
    ultimo = None
    for i in range(5):
        time.sleep(i * 3)
        try:
            q = urllib.request.Request(url + ("&" if "?" in url else "?") + "t=%d" % time.time(), headers={"Cache-Control": "no-cache", "User-Agent": "gate/1"})
            with urllib.request.urlopen(q, timeout=20) as f:
                return f.status, f.read(8 << 20)
        except urllib.error.HTTPError as e:
            if e.code == 404:
                return 404, b""
            ultimo = e
        except (urllib.error.URLError, OSError) as e:
            ultimo = e
    raise No("I cannot read what is online now: %s" % type(ultimo).__name__)


def controlla_edizione(r, vivo, sito, chiavi, adesso=None):
    stato, b = scarica(vivo + RICEVUTA)
    prima = stato == 404 or stato == 200 and b.lstrip()[:1] != b"{"
    if stato != 200 and not prima:
        raise No("I cannot read what is online now")
    v = None if prima else leggi_ricevuta(b, sito, chiavi)
    if v is not None and canonico(v) == canonico(r):
        return "the edition online"
    try:
        quando = calendar.timegm(time.strptime(r["quando"], "%Y-%m-%dT%H:%M:%SZ"))
    except ValueError:
        raise No("the date of the receipt is wrong")
    if not -600 <= (time.time() if adesso is None else adesso) - quando <= VECCHIA:
        raise No("the receipt is too old, or comes from the future")
    if prima:
        if r["edizione"] != 1 or r["precedente"] != ZERO:
            raise No("nothing with a receipt is online, but this is not the first edition")
        return "first edition"
    if r["edizione"] <= v["edizione"]:
        raise No("the edition does not go up: online %d, here %d" % (v["edizione"], r["edizione"]))
    if r["precedente"] != sha(b):
        raise No("this edition does not follow the one online")
    return "follows edition %d" % v["edizione"]


def gia_in_linea(file, vivo):
    """Is the site online, file by file, exactly this folder? If not, it has to be published again."""
    for n, b in file.items():
        if n == "404.html":
            continue
        try:
            stato, q = scarica(vivo + n)
        except No:
            return False
        if stato != 200 or q != b:
            return False
    return True


def main(argv=None):
    a = argparse.ArgumentParser()
    a.add_argument("--sito", required=True)
    a.add_argument("--chiavi", required=True)
    a.add_argument("--cartella", required=True)
    a.add_argument("--uscita", default="")
    a.add_argument("--vivo", default="")
    a.add_argument("--copia", default="")
    a.add_argument("--vetrina", default="")
    a.add_argument("--motori", default="{}")
    a = a.parse_args(argv)
    chiavi = leggi_chiavi(a.chiavi)
    file = leggi_cartella(a.cartella)
    if RICEVUTA not in file:
        raise No("there is no receipt")
    r = leggi_ricevuta(file[RICEVUTA], a.sito, chiavi)
    controlla_file(file, r)
    controlla_numeri(file)
    segue, prova = "not compared with the site", bool(re.match(r"http://127\.0\.0\.1:\d+/\Z", a.vivo))
    if a.vivo:
        if a.vivo != "https://%s/" % a.sito and not prova:
            raise No("this is not the address of the site")
        segue = controlla_edizione(r, a.vivo, a.sito, chiavi)
    if a.copia:
        if not re.match(r"https://[a-z0-9.-]+/[\w/.-]*\Z", a.vetrina) and not (prova and re.match(r"http://127\.0\.0\.1:\d+/\Z", a.vetrina)) or not a.vivo:
            raise No("I do not know where the signed numbers are")
        try:
            motori = json.loads(a.motori)
            stato, b = scarica(a.vivo + NUMERI)
            vivo = json.loads(b.decode("utf-8")) if stato == 200 and b[:1] == b"{" else {}
            if vivo:
                [(v["x"], v["al"]) for v in vivo["n"].values()] and dict(vivo.get("edizioni", {})) and dict(vivo.get("serie", {}))
        except (ValueError, AttributeError, KeyError, TypeError):
            raise No("the numbers online cannot be read")
        copia = leggi_cartella(a.copia)
        segue += ", %d numbers new" % controlla_copia(file, copia, a.vetrina, motori, vivo)
        file = copia
    if a.uscita:
        if os.path.exists(a.uscita):
            raise No("the output folder is already there")
        for n, b in file.items():
            v = os.path.join(a.uscita, *n.split("/"))
            os.makedirs(os.path.dirname(v), exist_ok=True)
            with open(v, "xb") as f:
                f.write(b)
        if a.vivo and os.environ.get("GITHUB_OUTPUT"):
            serve = os.environ.get("GITHUB_EVENT_NAME") != "schedule" or not gia_in_linea(file, a.vivo)
            segue += ", to publish" if serve else ", nothing to publish"
            with open(os.environ["GITHUB_OUTPUT"], "a", encoding="ascii") as f:
                f.write("pubblica=%s\n" % ("si" if serve else "no"))
    print("YES: %s, edition %d, %d files, %s" % (a.sito, r["edizione"], len(r["file"]), segue))
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except No as e:
        print("NO: %s. Nothing is published, the previous edition stays online." % e, file=sys.stderr)
        sys.exit(1)
    except Exception as e:  # any surprise is a no
        print("NO: the check could not finish (%s). Nothing is published." % type(e).__name__, file=sys.stderr)
        sys.exit(1)
