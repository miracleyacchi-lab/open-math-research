"""Build the 61 Schur certificates from the existing diagonal-stack seeds.
Each repeated head needs only its coordinate multipliers. A matrix entry
and every row map can be recovered without the verification traces.
"""
from pathlib import Path
import sys,csv,json,zlib,base64,tempfile
import numpy as np
from verify107 import cases,LCG,P
from head_schur import pivot_search,matrices,sha,HERE,rows
def templates(c):
    a,h,k,q,n=[c[key] for key in ('a','h','k','q','templates')]
    gen=LCG(c['seed'])
    marks=np.zeros((k,a+2*h))
    marks[:,:a]=np.eye(a)[:k]
    for start in (a,a+h):marks[:,start:start+h]=gen.draw(k*h).reshape(k,h)
    pure=gen.draw(n*a*(a+2*h+4)).reshape(n,a,-1).astype(float)
    scales=1+LCG(c['scale']).draw(q*a).reshape(q,a)%1008
    return marks,pure,scales
def active(a,h,v):
    rem=[]
    for t,pt in enumerate(v):
        for u in (a,a+h+2):
            rem.append(t*len(pt)+u+int(np.flatnonzero(pt[u:u+h+2])[0]))
    return rem
def sample(c,piv):
    a,m,h,k,q,n,r,b=[c[key] for key in ('a','m','h','k','q','templates','d','border')]
    marks,pure,w=templates(c)
    l=a*(a+2*h+4)+4*k
    C=rows(marks,a,h)
    assert C.shape==(k*(a+2*h),a*h*h) and l-b-2*a==r
    p=[];j=[];R=[]
    for i,M in enumerate(matrices(a,h,k,marks,pure)):
        keep=np.delete(np.arange(l),active(a,h,pure[i]))
        order,schur=piv(M[keep],b)
        ids=keep[order]
        p.append(ids[:b].tolist());j.append(ids[b:].tolist())
        assert schur.shape==(r,a*h*h)
        R.append(schur)
    S=np.vstack([C,*[(R[i%n]*np.repeat(w[i],h*h))%P for i in range(q)]])
    assert S.shape==(k*(a+2*h)+q*r,a*h*h)
    e=piv(S,a*h*h)[0][:a*h*h]
    return dict(case=c,inputs=sha(b''.join(x.astype('<u2').tobytes() for x in (marks,pure,w))),
                core=sha(S[e].astype('<u2').tobytes()),p=p,j=j,e=e.tolist())
def targets():
    pairs=[(int(t['a']),int(t['m'])) for t in csv.DictReader((HERE/'pending61.csv').open())]
    lookup={(c['a'],c['m']):c for c in cases()}
    assert len(set(pairs))==len(pairs)==61
    return [lookup[pair] for pair in pairs]
def build(dest):
    dest.mkdir(parents=True,exist_ok=True)
    with tempfile.TemporaryDirectory() as tmp:
        piv=pivot_search(tmp)
        for c in targets():
            k=f"{c['a']}_{c['m']}"
            data=sample(c,piv)
            f=dest/(k+'.json')
            f.write_text(json.dumps(data,separators=(',',':'))+'\n')
            print(k,c['q'],c['templates'],c['border'],c['a']*c['h']**2,sha(f.read_bytes()),flush=True)
def pack(dest,directory):
    a={}
    for c in targets():
        k=f"{c['a']}_{c['m']}"
        b=(dest/(k+'.json')).read_bytes()
        assert json.loads(b)['case']==c
        a[k]=dict(sha256=sha(b),zlib_base64=base64.b64encode(zlib.compress(b,9)).decode())
    (directory/'templates61.json').write_text(json.dumps(a,indent=2)+'\n')
def restore(dest,directory):
    result=json.loads((directory/'templates61.json').read_text())
    assert len(result)==61
    dest.mkdir(parents=True,exist_ok=True)
    for c in targets():
        k=f"{c['a']}_{c['m']}"
        t=result[k]
        b=zlib.decompress(base64.b64decode(t['zlib_base64'],validate=True))
        assert sha(b)==t['sha256']
        d=json.loads(b)
        assert d['case']==c and d['inputs']==sha(b''.join(x.astype('<u2').tobytes() for x in templates(c)))
        assert len(d['p'])==len(d['j'])==c['templates']
        for p,j in zip(d['p'],d['j']):
            assert len(p)==c['border'] and len(j)==c['d']
            assert len(set(p+j))==len(p)+len(j)
            assert min(p+j)>=0 and max(p+j)<len(p)+len(j)+2*c['a']
        assert len(d['e'])==len(set(d['e']))==c['a']*c['h']**2
        assert min(d['e'])>=0 and max(d['e'])<c['k']*(c['a']+2*c['h'])+c['q']*c['d']
        (dest/(k+'.json')).write_bytes(b)
    print('Matched all 61 certificate hashes and all factor inputs')
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    dest=Path(sys.argv[2])
    if sys.argv[1]=='build':build(dest)
    elif sys.argv[1]=='pack':pack(dest,HERE)
    elif sys.argv[1]=='restore':restore(dest,HERE)
    else:raise SystemExit('Use build/pack/restore followed by a data directory')
