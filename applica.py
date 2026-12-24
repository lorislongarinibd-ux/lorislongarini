#!/usr/bin/env python3
"""Rimette i numeri di numeri.json dentro le pagine: caselle data-n, date data-al, scene e descrizioni di scene.json.
Uso: python3 applica.py CARTELLA_SITO [--prova]. Con --prova dice solo se qualcosa cambierebbe. Si ferma se manca una voce."""
import json,re,sys,pathlib,html
MESI='January February March April May June July August September October November December'.split()
def scritto(v,crudo=False,d=None):
    x=v['x']; d=v.get('dec',0) if d is None else d
    return (f'{x:.{d}f}' if d else str(int(x))) if crudo else f'{x:,.{d}f}'
def giorno(v): a,m,g=v['al'].split('-'); return f'{int(g)} {MESI[int(m)-1]} {a}'
def vero(c,N): m=re.match(r'([\w.]+)([=>])([\d.]+)$',c); x=N[m[1]]['x']; return x==float(m[3]) if m[2]=='=' else x>float(m[3])
def riempi(t,N):
    t=re.sub(r'⟦\?([\w.=>]+)\|([^⟧]*)⟧',lambda m:m[2] if vero(m[1],N) else '',t)
    if t.startswith('@'): return N[t]
    if t.startswith('#'): return json.loads(scritto(N[t[1:]],True))
    t=re.sub(r'⟦al:([\w.]+)⟧',lambda m:giorno(N[m[1]]),t)
    return re.sub(r'⟦([\w.]+)⟧',lambda m:scritto(N[m[1]]),t)
def metti(d,k,v):
    p=k.split('.')
    for q in p[:-1]: d=d[int(q)] if isinstance(d,list) else d[q]
    q=int(p[-1]) if isinstance(d,list) else p[-1]; assert type(d[q]) in(str,int,float) or type(v) is list is type(d[q]),k; d[q]=float(v) if type(d[q]) is float else v
def derivati(N):
    """grandezze calcolate, mai scritte a mano: milioni interi, regole per granello, regole per punto"""
    r=N.get('liquidor.regole')
    if r and 'liquidor.grano' in N:
        g=next(k*10**e for e in range(12) for k in(1,2,5,7) if r['x']/(k*10**e)<=5000)
        for k,x in(('grano',g),('punto',max(1,g//100)),('regole_milioni',int(r['x']//10**6))):
            if 'liquidor.'+k in N: N['liquidor.'+k]=dict(N['liquidor.'+k],x=x,al=r['al'])
    return N
def serie(D):
    """la curva: un punto per data, si aggiunge da se' quando il numero del giorno ha una data nuova; al massimo 400"""
    N,C=D['n'],D.setdefault('serie',{}); v=N.get('concordgrid.numero_del_giorno')
    if v:
        c=C.get('concordgrid.curva',[])
        if not c or v['al']>c[-1][0]: c=c+[[v['al'],v['x']]]
        elif v['al']==c[-1][0]: c=c[:-1]+[[v['al'],v['x']]]
        C['concordgrid.curva']=c[-400:]
    return C
def guardie(N,S):
    """frasi vere solo a certe condizioni: se la condizione cade, la pagina va riscritta e il sito resta com'era"""
    for r,sc in S.items():
        for id,x in sc.get('valid_if',{}).items():
            if N[id]['x']!=x: raise SystemExit(f'FERMO {r}: {id} vale {N[id]["x"]}, il testo vale solo per {x}')
SCENA=re.compile(r'(<script type="application/json" id="fatti">)(.*?)(</script>)',re.S)
def pagina(s,N,sc):
    f=lambda g:lambda m:m[1]+html.escape(g(N[m[2]]),quote=False)+m[4]
    s=re.sub(r'(<[a-z][^<>]*\sdata-n="([\w.]+)"[^<>]*>)([^<]*)(<)',lambda m:m[1]+scritto(N[m[2]],d=int(q[1]) if (q:=re.search(r'\sdata-d="(\d)"',m[1])) else None)+m[4],s)
    s=re.sub(r'(<[a-z][^<>]*\sdata-al="([\w.]+)"[^<>]*>)([^<]*)(<)',f(giorno),s)
    s=re.sub(r'(<[a-z][^<>]*\sdata-se="([\w.]+[=>][\d.]+)")( hidden)?([^<>]*>)',lambda m:m[1]+('' if vero(m[2],N) else ' hidden')+m[4],s)
    if sc.get('scene'):
        m=SCENA.search(s); d=json.loads(m[2].replace('<\\/','</'))
        for k,t in sc['scene'].items(): metti(d,k,riempi(t,N))
        s=s[:m.start(2)]+json.dumps(d,ensure_ascii=False).replace('</','<\\/')+s[m.end(2):]
    for k,t in sc.get('meta',{}).items():
        s,c=re.subn(r'(<meta (?:name|property)="%s" content=")[^"]*'%re.escape(k),lambda m:m[1]+html.escape(riempi(t,N)),s); assert c==1,k
    return s
def sito(C,prova=False):
    C=pathlib.Path(C); F=C/'numeri/numeri.json'; o=F.read_text(encoding='utf8'); D=json.loads(o); N=derivati(D['n']); c0=serie(D); N=dict(N,**{'@'+k:v for k,v in c0.items()}); S=json.loads((C/'numeri/scene.json').read_text(encoding='utf8')); guardie(N,S); c=[]
    t=json.dumps(D,ensure_ascii=False,indent=0)+'\n'
    if t!=o:
        c.append('numeri/numeri.json')
        if not prova: F.write_text(t,encoding='utf8')
    for p in sorted(C.rglob('*.html')):
        r=str(p.relative_to(C))
        if r.startswith('.'): continue
        s=p.read_text(encoding='utf8'); t=pagina(s,N,S.get(r,{}))
        if t!=s:
            c.append(r)
            if not prova: p.write_text(t,encoding='utf8')
    return c
if __name__=='__main__':
    c=sito(sys.argv[1],'--prova' in sys.argv); print('cambiate:' if c else 'niente da cambiare',*c)
