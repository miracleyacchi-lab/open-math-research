"""Remove the shared equations in the original diagonal-stack basis.
Only the new small blocks are tested for invertibility. Earlier border
inputs and Schur rows are compared against their saved hashes.
"""
from pathlib import Path
import json,tempfile,sys,zlib,base64
import numpy as np
from template_pivots import HERE,targets,templates,restore,rows,matrices,P,sha,pivot_search
from verify_templates import digest,invert
from verify107 import eliminate
from gram import mul

def compress(record,prior,pivot):
    c=record['case']
    a,h,k,q,n,r,b,N=[c[t] for t in ('a','h','k','q','templates','d','border','N')]
    marks,pure,w=templates(c)
    C=rows(marks,a,h)
    K=np.zeros((a*h*h,N))
    offset=0
    top=[];cols=[];sizes=[];checks=[]
    for i in range(a):
        entries=[t*(a+2*h)+i for t in range(k)]
        if i<k:entries.extend(range(i*(a+2*h)+a,(i+1)*(a+2*h)))
        col=i*h*h
        A=C[entries,col:col+h*h]
        rank,T,pivs=eliminate(A,h*h,True)
        free=[j for j in range(h*h) if j not in pivs]
        assert len(free)==c['n1' if i<k else 'n0']
        local=pivot(A[:,pivs],rank)[0][:rank]
        AA=A[local][:,pivs]
        _,check=invert(AA)
        checks.append(check)
        sizes.append(rank)
        top.extend(entries[int(j)] for j in local)
        cols.extend(col+j for j in pivs)
        L=K[col:col+h*h,offset:offset+len(free)]
        L[free]=np.eye(len(free))
        L[pivs]=(-T[:rank,free])%P
        offset+=len(free)
    assert offset==N and len(top)+N==a*h*h
    assert np.count_nonzero(mul(C,K))==0
    assert np.sum(np.count_nonzero(C[top][:,cols],axis=1))==sum(np.count_nonzero(C[top[u:v]][:,cols[u:v]]) for u,v in zip(np.cumsum([0]+sizes),np.cumsum(sizes)))
    # C[top,cols] is block diagonal. Its diagonal blocks have been inverted above.
    R=[]
    for M,p,j,t in zip(matrices(a,h,k,marks,pure),record['p'],record['j'],prior['borders'],strict=True):
        assert digest(M[p,:b])==t[1]
        order,schur=pivot(M[p+j],b)
        assert np.array_equal(order,np.arange(len(p)+len(j))) and digest(schur)==t[3]
        R.append(schur.astype(float))
    Y=np.vstack([mul(R[i%n]*np.repeat(w[i],h*h)%P,K) for i in range(q)])
    assert Y.shape==(q*r,N)
    bot=pivot(Y,N)[0][:N]
    _,last=invert(Y[bot])
    return dict(top=top,cols=cols,bot=bot.tolist(),sizes=sizes,
                basis=digest(K),blocks=sha(json.dumps(checks).encode()),last=last)

def build(out):
    if not __debug__:raise RuntimeError('Assertions required')
    prior=json.loads((HERE.parent/'records/integration/inverses61.json').read_text())
    assert prior['certificate_file']==sha((HERE/'templates61.json').read_bytes())
    result={}
    with tempfile.TemporaryDirectory() as tmp:
        restore(Path(tmp),HERE)
        pivot=pivot_search(tmp)
        for c in targets():
            k=f"{c['a']}_{c['m']}"
            v=compress(json.loads((Path(tmp)/(k+'.json')).read_text()),prior['results'][k],pivot)
            raw=json.dumps(v,separators=(',',':')).encode()
            result[k]=dict(sha256=sha(raw),zlib_base64=base64.b64encode(zlib.compress(raw,9)).decode())
            print(k,len(v['top']),len(v['bot']),max(v['sizes']),flush=True)
    out.write_text(json.dumps(result,indent=1)+'\n')
if __name__=='__main__':build(Path(sys.argv[1]))
