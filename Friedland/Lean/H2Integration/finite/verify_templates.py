"""Check the archived row maps by explicit inverses and Schur identities.
This verifier never invokes the search code. Operations over F_1009 are
exact within the integer range of binary64. This is an external check.
"""
import json,tempfile,sys
from pathlib import Path
import numpy as np
from template_pivots import HERE,targets,templates,restore,sha,rows,matrices,P
from gram import mul,checked

def digest(A):
    assert np.array_equal(A,A.astype('<u2')) and np.max(A)<P
    return sha(A.astype('<u2').tobytes())

def invert(A):
    assert A.shape==(len(A),len(A)) and A.shape[0]*P**2<2**52
    inv=checked(A)
    assert np.array_equal(mul(inv,A),np.eye(len(A)))
    return inv, [len(A),digest(A),digest(inv)]

def verify(record):
    c=record['case']
    a,h,k,q,n,b=[c[t] for t in ('a','h','k','q','templates','border')]
    assert c['scale']==173 and c['m']==2*q+h and c['d']==a*(a-2*h-2)+4*k
    marks,pure,w=templates(c)
    assert w.min()>0 and w.max()<P
    borders=[]
    R=[]
    for M,p,j in zip(matrices(a,h,k,marks,pure),record['p'],record['j'],strict=True):
        B,W=M[:,:b],M[:,b:]
        v,t=invert(B[p])
        H=mul(B[j],v)
        assert np.array_equal(mul(H,B[p]),B[j])
        r=(W[j]-mul(H,W[p]))%P
        R.append(r)
        borders.append(t+[digest(r)])
    S=np.vstack([rows(marks,a,h),*[(R[i%n]*np.repeat(w[i],h*h))%P for i in range(q)]])
    E=S[record['e']]
    assert digest(E)==record['core']
    _,core=invert(E)
    return dict(borders=borders,core=core)

def main(dest):
    if not __debug__:raise ValueError('Assertions required')
    out={'certificate_file':sha((HERE/'templates61.json').read_bytes()),
         'format':'F1009, uint16 little-endian, row-major. Dimension, SHA256(minor), SHA256(inverse), optional SHA256(Schur rows)',
         'results':{}}
    with tempfile.TemporaryDirectory() as tmp:
        restore(Path(tmp),HERE)
        for c in targets():
            k=f"{c['a']}_{c['m']}"
            x=verify(json.loads((Path(tmp)/(k+'.json')).read_text()))
            out['results'][k]=x
            print(k,len(x['borders']),x['core'][0],flush=True)
    assert len(out['results'])==61 and sum(len(r['borders']) for r in out['results'].values())==157
    dest.write_text(json.dumps(out,indent=1)+'\n')
if __name__=='__main__':main(Path(sys.argv[1]))
