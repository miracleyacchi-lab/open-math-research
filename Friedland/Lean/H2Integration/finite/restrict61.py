"""Check the 157 template restrictions using the archived block bases.
No new pivots or inverses of the border and final matrices are verified
in this pass. The earlier digests bind all inputs to the same cases.
"""
from pathlib import Path
import sys,json,base64,zlib,tempfile
import numpy as np
from template_pivots import HERE,P,targets,restore,templates,rows,matrices,sha
from verify_templates import digest
from gram import inv,mul
from sparse61 import packed

def run(record,core,prior):
    c=record['case']
    a,h,k,q,n,b,N=[c[t] for t in ('a','h','k','q','templates','border','N')]
    marks,pure,w=templates(c)
    C=rows(marks,a,h)
    K=np.zeros((a*h*h,N))
    offset=r=0
    labels=[]
    for i,t in enumerate(core['sizes']):
        top=core['top'][r:r+t]
        piv=core['cols'][r:r+t]
        lo=i*h*h
        free=sorted(set(range(lo,lo+h*h))-set(piv))
        X=inv(C[top][:,piv])
        labels.extend([i]*len(free))
        K[free,offset:offset+len(free)]=np.eye(len(free))
        K[piv,offset:offset+len(free)]=(-mul(X,C[top][:,free]))%P
        offset+=len(free)
        r+=t
    assert digest(K)==core['basis']
    labels=np.array(labels)
    i,j=K.nonzero()
    assert np.array_equal(i//(h*h),labels[j])
    batches=[]
    U=[]
    for M,p,j,exp in zip(matrices(a,h,k,marks,pure),record['p'],record['j'],prior['borders'],strict=True):
        B,W=M[:,:b],M[:,b:]
        V=inv(B[p])
        assert digest(V)==exp[2]
        S=(W[j]-mul(mul(B[j],V),W[p]))%P
        assert digest(S)==exp[3]
        Z=mul(S,K)
        batches.append(packed(S,K,Z))
        U.append(Z)
    final=np.vstack([(U[i%n]*w[i,labels])%P for i in range(q)])[core['bot']]
    assert digest(final)==core['last'][1]
    return dict(before=q,after=n,rows_saved=(q-n)*c['d'],
                terms=sum(i[3] for i in batches),
                digest=sha(json.dumps(batches,separators=(',',':')).encode()))

def main(dest):
    if not __debug__:raise ValueError('Assertions required')
    files=[HERE/'templates61.json',HERE/'core61.json',HERE.parent/'records/integration/inverses61.json',
           HERE/'sparse61.py',HERE.parent/'integration/SparseProduct.lean']
    hashes={p.name:sha(p.read_bytes()) for p in files}
    cores=json.loads(files[1].read_text())
    prior=json.loads(files[2].read_text())
    assert prior['certificate_file']==hashes['templates61.json']
    out={'dependencies':hashes,'format':'external template restrictions using sparse61.packed','results':{}}
    with tempfile.TemporaryDirectory() as tmp:
        restore(Path(tmp),HERE)
        for c in targets():
            key=f"{c['a']}_{c['m']}"
            data=cores[key]
            src=zlib.decompress(base64.b64decode(data['zlib_base64'],validate=True))
            assert sha(src)==data['sha256']
            rec=json.loads((Path(tmp)/(key+'.json')).read_text())
            out['results'][key]=run(rec,json.loads(src),prior['results'][key])
            print(key,out['results'][key]['after'],flush=True)
    assert len(out['results'])==61
    dest.write_text(json.dumps(out,indent=1)+'\n')
if __name__=='__main__':main(Path(sys.argv[1]))
