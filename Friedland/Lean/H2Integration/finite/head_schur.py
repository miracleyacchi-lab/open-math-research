"""Extract Schur pivots from the retained head inputs. The output is
an external finite-field record, not an assertion of Lean validation."""
from pathlib import Path
import ctypes as ct, subprocess, tempfile, sys, re, json, hashlib, csv
import numpy as np
from local_products import rows
from gram import mul, checked
P=1009
HERE=Path(__file__).resolve().parent
def sha(s):return hashlib.sha256(s).hexdigest()

def decoded(src, name, n):
    raw=re.search(name+r' := #\[(.*?)\]',src,re.S)
    if raw:a=[int(x) for x in raw[1].split(',') if x.strip()]
    else:
        codes=re.findall(name+r'Code(\d+) : Array ℕ := #\[(.*?)\]',src,re.S)
        assert [int(i) for i,_ in codes]==list(range(len(codes)))
        decode=re.search(name+r' := HeadCoreLiteralCodec.decode (\d+) (.*)',src)
        assert int(decode[1])==n
        assert re.findall(name+r'Code(\d+)',decode[2])==[i for i,_ in codes]
        chunks=[int(x) for _,c in codes for x in c.split(',') if x.strip()]
        a=[(x>>(10*k))&1023 for x in chunks for k in range(128)][:n]
    assert len(a)==n
    return np.array(a,dtype=np.float64)

def factors(work,a,m):
    base=work/f'ReuseHeadCoreAnchor{a}_{m}.lean'
    code=base.read_text()
    h,k=map(int,re.search(r'localMatrix .*?\(h:=(\d+)\) \(k:=(\d+)\)',code).groups())
    q=(m-h)//2
    f=base.with_name(base.stem+'Input.lean')
    assert 2*q+h==m and (a*m*m+a+2*m-3)//(a+2*m-2)==a*q+k
    s=f.read_text()
    marks=decoded(s,'marks',k*(a+2*h)).reshape(k,-1)
    pure=decoded(s,'pure',q*a*(a+2*h+4)).reshape(q,a,-1)
    return sha(s.encode()),marks,pure,h,k,q

def matrices(a,h,k,marks,pure):
    H=h+2
    last=np.zeros((k,4,a,H,H))
    for t,v in enumerate(marks):
        for j in range(2):
            last[t,j,:,j,2:]=np.outer(v[:a],v[a+h:])
            last[t,j+2,:,2:,j]=np.outer(v[:a],v[a:a+h])
    pos=np.arange(a*H*H).reshape(a,H,H)
    border=np.concatenate((pos[:,:2,:].reshape(a,-1),pos[:,2:,:2].reshape(a,-1)),1)
    order=np.r_[border.ravel(),pos[:,2:,2:].ravel()]
    assert np.array_equal(np.sort(order),np.arange(len(order)))
    for v in pure:
        yield np.vstack((rows(v,a,H),last.reshape(k*4,-1)))[:,order]%P

def pivot_search(tmp):
    f=Path(tmp)/'pivot.so'
    subprocess.run(['g++','-shared','-fPIC','-std=c++17','-O3','-o',str(f),str(HERE/'pivot.cpp')],check=True)
    lib=ct.CDLL(str(f))
    arr=np.ctypeslib.ndpointer(dtype=np.int32,flags=('C_CONTIGUOUS','WRITEABLE'))
    lib.reduce1009.argtypes=[ct.c_int]*3+[arr,arr]
    lib.reduce1009.restype=ct.c_int
    def pivot(A,n):
        M=np.array(A,dtype=np.int32,order='C',copy=True)
        assert 0<=M.min() and M.max()<P and np.array_equal(A,M)
        order=np.empty(len(A),dtype=np.int32)
        got=lib.reduce1009(*M.shape,n,M,order)
        if got!=n:raise ValueError((M.shape,n,got))
        assert np.array_equal(np.sort(order),np.arange(len(A)))
        assert not M[n:,:n].any()
        return order,M[n:,n:]
    return pivot

def make(work,a,m,pivot):
    digest,marks,pure,h,k,q=factors(work,a,m)
    C=rows(marks,a,h)
    b,c=4*a*(h+1),a*h*h
    l=a*(a+2*h+4)+4*k
    r=l-b-2*a
    assert r>0
    stack=[C];p=[];j=[]
    for i,M in enumerate(matrices(a,h,k,marks,pure)):
        assert M.shape==(l,b+c)
        # Each point has two Euler relations, so two rows can be discarded
        # where the corresponding homogeneous coordinates are nonzero.
        rem=[]
        for t,v in enumerate(pure[i]):
            for u in (a,a+h+2):
                rem.append(t*len(v)+u+int(np.flatnonzero(v[u:u+h+2])[0]))
        keep=np.delete(np.arange(l),rem)
        order,schur=pivot(M[keep],b)
        ids=keep[order]
        p.append(ids[:b].tolist());j.append(ids[b:].tolist())
        assert schur.shape==(r,c)
        if i==0 or (a,m)==(13,23):
            P0=M[ids[:b],:b];Q=M[ids[b:],:b]
            W=M[:,b:]
            explicit=(W[ids[b:]]-mul(mul(Q,checked(P0)),W[ids[:b]]))%P
            assert np.array_equal(schur,explicit)
        stack.append(schur)
    S=np.vstack(stack)
    e=pivot(S,c)[0][:c]
    return dict(a=a,m=m,q=q,k=k,h=h,b=b,c=c,l=l,r=r,s=len(C),input_sha256=digest,
        core_sha256=sha(S[e].astype('<u2').tobytes()),p=p,j=j,e=e.tolist())

def run(work,dest):
    if not __debug__:raise RuntimeError('Assertions required')
    cases=[(int(v['a']),int(v['m'])) for v in csv.DictReader((HERE/'pending61.csv').open())]
    all_heads=[(a,m) for a,m in cases if (work/f'ReuseHeadCoreAnchor{a}_{m}Input.lean').exists()]
    assert len(all_heads)==22
    dest.mkdir(parents=True,exist_ok=True)
    with tempfile.TemporaryDirectory() as tmp:
        piv=pivot_search(tmp)
        for a,m in sorted(all_heads,key=lambda x:x!=(13,23)):
            d=make(work,a,m,piv)
            path=dest/f'{a}_{m}.json'
            path.write_text(json.dumps(d,separators=(',',':'))+'\n')
            print(a,m,d['q'],d['b'],d['c'],d['r'],sha(path.read_bytes()),flush=True)
if __name__=='__main__':run(Path(sys.argv[1]),Path(sys.argv[2]))
