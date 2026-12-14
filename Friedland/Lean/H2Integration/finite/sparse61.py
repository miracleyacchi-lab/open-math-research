"""Derive packed right inverses from the archived minors and compare all
hashes. External arithmetic replay only. No pivot search and no replacement
of the Lean proof of any leaf. 39-bit slots match SparseProduct.lean.
"""
from pathlib import Path
import sys,json,base64,zlib,tempfile,hashlib
import numpy as np
from template_pivots import HERE,P,targets,restore,templates,rows,matrices,sha
from verify_templates import digest
from gram import inv,mul

def pack(x):
    n=len(x)
    if n<=8:
        return sum(a<<(39*i) for i,a in enumerate(x))
    k=n//2
    return pack(x[:k])+(pack(x[k:])<<(39*k))

def packed(A,X,Y):
    u,v=A.shape
    n=X.shape[1]
    assert X.shape==(v,n) and Y.shape==(u,n) and v<=262144
    for t in (A,X,Y):
        assert np.array_equal(t,t.astype('<u2')) and t.max()<1009
    m=pack([1023]*n)
    L=pack([(1<<29)-1]*n)
    words=[pack(t)&m for t in X.astype(int).tolist()]
    sink=hashlib.sha256()
    for t in words:sink.update(t.to_bytes((39*n+7)//8,'little'))
    count=0
    for a,y in zip(A.astype(int),((-Y)%P).astype(int).tolist(),strict=True):
        idx=a.nonzero()[0].tolist()
        count+=len(idx)
        z=pack(y)+sum(int(a[j])*words[j] for j in idx)
        if z != 1009*((z//1009)&L):raise ValueError('word mismatch')
    return [u,v,n,count,sink.hexdigest()]

def unit(A,expected):
    assert len(A)==expected[0] and digest(A)==expected[1]
    X=inv(A)
    assert digest(X)==expected[2]
    return X,packed(A,X,np.eye(len(A)))

def run(record,core,prior):
    c=record['case']
    a,h,k,q,n,b,N=[c[t] for t in ('a','h','k','q','templates','border','N')]
    marks,pure,w=templates(c)
    batches=[]
    C=rows(marks,a,h)
    K=np.zeros((a*h*h,N))
    offset=r=0
    checks=[]
    for i,t in enumerate(core['sizes']):
        top=core['top'][r:r+t]
        piv=core['cols'][r:r+t]
        lo=i*h*h
        assert all(lo<=j<lo+h*h for j in piv)
        free=sorted(set(range(lo,lo+h*h))-set(piv))
        A=C[top][:,piv]
        X=inv(A)
        checks.append([t,digest(A),digest(X)])
        batches.append(packed(A,X,np.eye(t)))
        K[free,offset:offset+len(free)]=np.eye(len(free))
        K[piv,offset:offset+len(free)]=(-mul(X,C[top][:,free]))%P
        offset+=len(free)
        r+=t
    assert offset==N and r+N==a*h*h and len(core['sizes'])==a
    assert digest(K)==core['basis'] and sha(json.dumps(checks).encode())==core['blocks']
    batches.append(packed(C[core['top']],K,np.zeros((r,N))))
    R=[]
    for M,p,j,exp in zip(matrices(a,h,k,marks,pure),record['p'],record['j'],prior['borders'],strict=True):
        B,W=M[:,:b],M[:,b:]
        V,t=unit(B[p],exp)
        H=mul(B[j],V)
        S=(W[j]-mul(H,W[p]))%P
        assert digest(S)==exp[3]
        batches.extend([t,packed(H,B[p],B[j]),packed(H,W[p],(W[j]-S)%P)])
        R.append(S)
    rows2=np.vstack([mul(R[i%n]*np.repeat(w[i],h*h)%P,K) for i in range(q)])
    _,t=unit(rows2[core['bot']],core['last'])
    batches.append(t)
    return batches

def main(dest):
    if not __debug__:raise ValueError('Assertions required')
    files=[HERE/'templates61.json',HERE/'core61.json',HERE.parent/'records/integration/inverses61.json',
           HERE.parent/'integration/SparseProduct.lean']
    hashes={p.name:sha(p.read_bytes()) for p in files}
    cores=json.loads(files[1].read_text())
    prior=json.loads(files[2].read_text())
    assert prior['certificate_file']==hashes['templates61.json']
    out={'dependencies':hashes,'format':'external only, SHA256 of ordered [rows, inner, columns, support size, SHA256(packed RHS rows in fixed little-endian bytes)] lists','results':{}}
    if dest.exists():
        old=json.loads(dest.read_text())
        if old['dependencies']==hashes:out=old
    with tempfile.TemporaryDirectory() as tmp:
        restore(Path(tmp),HERE)
        for c in targets():
            key=f"{c['a']}_{c['m']}"
            if key in out['results']:continue
            data=cores[key]
            src=zlib.decompress(base64.b64decode(data['zlib_base64'],validate=True))
            assert sha(src)==data['sha256']
            rec=json.loads((Path(tmp)/(key+'.json')).read_text())
            items=run(rec,json.loads(src),prior['results'][key])
            out['results'][key]=dict(products=len(items),rows=sum(t[0] for t in items),
                sparse_terms=sum(t[3] for t in items),dense_terms=sum(t[0]*t[1] for t in items),
                digest=sha(json.dumps(items,separators=(',',':')).encode()))
            print(key,out['results'][key]['products'],flush=True)
            f=dest.with_suffix('.partial')
            f.write_text(json.dumps(out,indent=1)+'\n')
            f.replace(dest)
    assert len(out['results'])==61
if __name__=='__main__':main(Path(sys.argv[1]))
