"""Mette i numeri della vetrina in una COPIA del sito: lo lancia ogni ora l'azione GitHub, anche a Mac spento. Un file solo, libreria standard, Python 3.10 o piu'.
Uso: aggiorna.py --azione SITO COPIA --vivo https://IL.SITO/ [--applica applica.py]      (di suo applica.py sta accanto a questo file, o in SITO/numeri)
Ambiente: VETRINA_URL, la funzione · VETRINA_CHIAVI, {"liquidor": "chiave pubblica base64", "concordgrid": "..."}: le passa il flusso, qui dentro non ce n'e' nessuna
Che cosa fa: legge la funzione; controlla firma, forma e catena; non scende mai sotto l'edizione che e' in linea adesso (la legge da IL.SITO/numeri/numeri.json), ne' sotto quella della cartella firmata; copia SITO in COPIA; nella copia, in numeri/numeri.json, cambia solo
x e al delle voci vive che ci trova, la curva in serie e il campo edizioni; lancia applica.py sulla copia. SITO, la cartella firmata, non la tocca mai. Se un motore non torna, o non risponde, per lui restano i numeri piu' freschi fra quelli in linea e quelli della cartella.
Esce con 0 a copia pronta: l'ultima riga, e $GITHUB_OUTPUT, dicono nuovo=si o nuovo=no (no: in linea c'e' gia' lo stesso). Con 1 se non si puo' andare avanti: la copia non c'e' e non si pubblica niente."""
import base64, hashlib, json, os, re, shutil, subprocess, sys, time, urllib.error, urllib.request
from pathlib import Path
VIVE = dict(liquidor='regole strategie_scritte scartate osservate in_prova ammesse'.split(), concordgrid='numero_del_giorno numero_da numero_a numero_di_partenza sfide_vinte sfide_perse tornate_indietro compiti_utili'.split())
# ---- Ed25519 (RFC 8032), solo il controllo: lo stesso di codice/firma.py
_P = 2 ** 255 - 19; _L = 2 ** 252 + 27742317777372353535851937790883648493; _D = -121665 * pow(121666, _P - 2, _P) % _P; _I = pow(2, (_P - 1) // 4, _P)
def _piu(a, b):
    A, B, C, D = (a[1] - a[0]) * (b[1] - b[0]) % _P, (a[1] + a[0]) * (b[1] + b[0]) % _P, 2 * a[3] * b[3] * _D % _P, 2 * a[2] * b[2] % _P
    e, f, g, h = B - A, D - C, D + C, B + A; return e * f % _P, g * h % _P, f * g % _P, e * h % _P
def _per(s, a):
    q = (0, 1, 1, 0)
    while s: q = _piu(q, a) if s & 1 else q; a = _piu(a, a); s >>= 1
    return q
def _x(y, segno):
    if y >= _P: return None
    q = (y * y - 1) * pow(_D * y * y + 1, _P - 2, _P) % _P
    if not q: return None if segno else 0
    x = pow(q, (_P + 3) // 8, _P); x = x * _I % _P if (x * x - q) % _P else x
    return None if (x * x - q) % _P else _P - x if x & 1 != segno else x
def _punto(b):
    y = int.from_bytes(b, 'little'); segno = y >> 255; y &= (1 << 255) - 1; x = _x(y, segno); return None if x is None else (x, y, 1, x * y % _P)
def _byte(a): z = pow(a[2], _P - 2, _P); x, y = a[0] * z % _P, a[1] * z % _P; return (y | (x & 1) << 255).to_bytes(32, 'little')
_B = _punto((4 * pow(5, _P - 2, _P) % _P).to_bytes(32, 'little'))
def _h(*b): return int.from_bytes(hashlib.sha512(b''.join(b)).digest(), 'little')
def vera(chiave, testo, f):
    """vero solo se la firma e' di quella chiave, su quel testo"""
    if len(chiave) != 32 or len(f) != 64: return False
    A, R, s = _punto(chiave), _punto(f[:32]), int.from_bytes(f[32:], 'little')
    if A is None or R is None or s >= _L: return False
    a, b = _per(s, _B), _piu(R, _per(_h(f[:32], chiave, testo) % _L, A)); return not (a[0] * b[2] - b[0] * a[2]) % _P and not (a[1] * b[2] - b[1] * a[2]) % _P
# ----
class No(Exception): pass
def canone(x): return json.dumps(x, ensure_ascii=False, sort_keys=True, separators=(',', ':')).encode()
def impronta(E): return hashlib.sha256(canone(E)).hexdigest()
def _giorno(x): return isinstance(x, str) and re.fullmatch(r'20\d\d-(0[1-9]|1[0-2])-(0[1-9]|[12]\d|3[01])', x)
def _numero(x): return type(x) is int and 0 <= x < 10 ** 14 or type(x) is float and 0 < x < 100 and re.fullmatch(r'\d{1,2}\.\d{1,2}', repr(x)) and not x.is_integer()      # come li scrivono JavaScript e Go: 88 e 87.93, mai 88.0
def buona(E, m, chiave):
    """firma della chiave conosciuta e forma del contratto"""
    try:
        if E['v'] != 1 or E['motore'] != m or E['chiave'] != chiave or type(E['edizione']) is not int or E['edizione'] < 1 or not re.fullmatch(r'[0-9a-f]{64}', E['prima']): return False
        if any(not k.startswith(m + '.') or set(v) not in ({'x', 'al'}, {'x', 'al', 'da', 'a'}) or not _giorno(v['al']) or not (_numero(v['x']) or re.fullmatch(r'[0-9a-f]{8}', str(v['x'])) and isinstance(v['x'], str)) or 'da' in v and not (_numero(v['da']) and _numero(v['a']) and v['da'] <= v['x'] <= v['a']) for k, v in E['n'].items()): return False
        C = E.get('curva', []); D = [p[0] for p in C]
        if C and (m != 'concordgrid' or len(C) > 400 or not all(len(p) == 2 and _giorno(p[0]) and _numero(p[1]) for p in C) or D != sorted(set(D))): return False
        return vera(base64.b64decode(chiave), canone({k: v for k, v in E.items() if k != 'firma'}), base64.b64decode(E['firma']))
    except (KeyError, TypeError, ValueError, AttributeError): return False
def scegli(L, segno, m, chiave):
    """l'ultima edizione, se tutta la fila delle ultime sessanta e' firmata, legata e continua quella che il sito ha gia' (segno: il suo numero e la sua impronta)"""
    L = sorted(L, key=lambda E: E.get('edizione') or 0) if isinstance(L, list) and all(isinstance(E, dict) and type(E.get('edizione')) is int for E in L) else []
    if not L or not all(buona(E, m, chiave) for E in L): raise No('una firma o una forma non torna')
    for a, b in zip(L, L[1:]):
        if b['prima'] != impronta(a) or b['edizione'] <= a['edizione']: raise No(f"la catena si rompe all'edizione {b['edizione']}")
    if segno:
        if L[-1]['edizione'] < segno['edizione']: raise No("mi danno edizioni piu' vecchie di quella del sito")
        g = [E for E in L if E['edizione'] == segno['edizione']]
        if g and impronta(g[0]) != segno['impronta'] or not g and L[0]['edizione'] == segno['edizione'] + 1 and L[0]['prima'] != segno['impronta']: raise No('non continua quella del sito')
    return L[-1]
def voci(E, m):
    """{voce viva: (valore, giorno)}: da e a del numero del giorno diventano due voci loro"""
    n = {k.partition('.')[2]: v for k, v in E['n'].items()}; g = n.get('numero_del_giorno') or {}
    if 'da' in g: n['numero_da'], n['numero_a'] = dict(x=g['da'], al=g['al']), dict(x=g['a'], al=g['al'])
    return {f'{m}.{k}': (n[k]['x'], n[k]['al']) for k in VIVE[m] if k in n}
def scarica(u, volte=4):
    """(risposta, contenuto); riprova, perche' una rete che inciampa non e' un no. 0 se non c'e' verso"""
    for i in range(volte):
        time.sleep(i * float(os.environ.get('PAUSA', 3)))
        try:
            with urllib.request.urlopen(urllib.request.Request(u, headers={'User-Agent': 'vetrina/1', 'Cache-Control': 'no-cache'}), timeout=30) as r: return r.status, r.read(6_000_000)
        except urllib.error.HTTPError as e:
            if e.code in (400, 404): return e.code, b''
        except (OSError, ValueError): pass
    return 0, b''
def segni_buoni(D): return all(m in VIVE and type(x['edizione']) is int and re.fullmatch(r'[0-9a-f]{64}', x['impronta']) for m, x in (D.get('edizioni') or {}).items())
def in_linea(vivo):
    """i numeri che il sito mostra adesso; {} se non li ha ancora. Se non si sa, ci si ferma: senza, si potrebbe tornare indietro"""
    r, b = scarica(f'{vivo}numeri/numeri.json?t={int(time.time())}')
    if r == 404: return {}
    try:
        V = json.loads(b) if r == 200 else None
        if isinstance(V['n'], dict) and segni_buoni(V): return V
    except (ValueError, KeyError, TypeError, AttributeError): pass
    raise No(f"non riesco a leggere i numeri che sono in linea ({r or 'nessuna risposta'})")
def main(a):
    o = dict(zip(a, a[1:])); L = [x for i, x in enumerate(a) if not x.startswith('--') and (not i or a[i - 1] not in ('--vivo', '--applica'))]; loc = r'http://127\.0\.0\.1:\d+/'; vivo, url = o.get('--vivo', ''), os.environ.get('VETRINA_URL', '')
    if '--azione' not in a or len(L) != 2 or not re.match(r'https://[\w.-]+/$|' + loc + '$', vivo) or not re.match('https://|' + loc, url): raise SystemExit(__doc__)
    S, C = Path(L[0]).resolve(), Path(L[1]).resolve(); chiavi = json.loads(os.environ['VETRINA_CHIAVI']); applica = next((p for p in (Path(o.get('--applica', '/niente')).resolve(), Path(__file__).resolve().parent / 'applica.py', S / 'numeri/applica.py') if p.is_file()), None)
    if C.exists() or S in C.parents or C in S.parents: raise No('la copia deve stare in una cartella nuova, fuori dal sito')
    if not applica: raise No('non trovo applica.py')
    D = json.loads((S / 'numeri/numeri.json').read_text(encoding='utf-8')); V = in_linea(vivo); segni = {}
    if not segni_buoni(D): raise No('il campo edizioni della cartella firmata non si legge')
    for m in VIVE:
        a1, a2 = ((x.get('edizioni') or {}).get(m) for x in (V, D)); vince = V if a1 and (not a2 or a1['edizione'] >= a2['edizione']) else D; s = a1 if vince is V else a2; E = None      # il punto da cui non si scende
        try:
            if not chiavi.get(m): raise No("la sua chiave non c'e' ancora")
            r, b = scarica(f'{url}?motore={m}&storia=1')
            if r != 200: raise No(f"la funzione non risponde ({r or 'niente'})")
            try: x = json.loads(b)
            except ValueError: x = None
            if x == [] and not s: raise No('ancora nessuna edizione')
            E = scegli(x, s, m, chiavi[m])
        except No as e: print(f"{m}: {e}; restano i numeri {'in linea' if vince is V else 'della cartella firmata'}")
        if E: N, curva, segni[m] = voci(E, m), E.get('curva'), dict(edizione=E['edizione'], impronta=impronta(E)); print(f"{m}: edizione {E['edizione']}")
        elif vince is V: N = {k: (v['x'], v['al']) for k, v in V['n'].items() if k in {f'{m}.{y}' for y in VIVE[m]} and _numero(v.get('x')) and _giorno(v.get('al'))}; curva, segni[m] = (V.get('serie') or {}).get('concordgrid.curva') if m == 'concordgrid' else None, s
        else:
            if s: segni[m] = s
            continue
        for k, (x, al) in N.items():
            if k in D['n']: D['n'][k] = dict(D['n'][k], x=x, al=al)
        if curva and 'concordgrid.numero_del_giorno' in D['n']: D.setdefault('serie', {})['concordgrid.curva'] = curva
    if segni: D['edizioni'] = segni
    try:
        shutil.copytree(S, C, symlinks=True, ignore=shutil.ignore_patterns('.git')); (C / 'numeri/numeri.json').write_text(json.dumps(D, ensure_ascii=False, indent=0) + '\n', encoding='utf-8')
        r = subprocess.run([sys.executable, '-I', str(applica), str(C)], capture_output=True, text=True, timeout=600); t = (r.stdout + r.stderr).strip(); print(t)
        if r.returncode: raise No('applica.py dice no: ' + (t.splitlines() or ['niente'])[-1][:200])
        nuovo = 'no' if canone(json.loads((C / 'numeri/numeri.json').read_text(encoding='utf-8'))) == canone(V) else 'si'
    except BaseException: shutil.rmtree(C, ignore_errors=True); raise
    if os.environ.get('GITHUB_OUTPUT'):
        with open(os.environ['GITHUB_OUTPUT'], 'a', encoding='utf-8') as f: f.write(f'nuovo={nuovo}\n')
    print(f'nuovo={nuovo}'); return 0
if __name__ == '__main__':
    try: sys.exit(main(sys.argv[1:]))
    except (No, OSError, ValueError, KeyError, TypeError, subprocess.SubprocessError) as e: print(f'NO: {e if isinstance(e, No) else type(e).__name__ + " " + str(e)[:200]}. Non si pubblica niente.', file=sys.stderr); sys.exit(1)
