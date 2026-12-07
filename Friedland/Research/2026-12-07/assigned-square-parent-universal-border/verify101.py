import numpy as np, random, subprocess, tempfile, json, hashlib
from pathlib import Path
ROOT=Path(__file__).resolve().parent
P=101
def border(a,m,r,seed):
    rng=np.random.default_rng(seed);b=m+2
    X=rng.integers(P,size=(r,a),dtype=np.int64);Y=rng.integers(P,size=(r,m),dtype=np.int64);Z=rng.integers(P,size=(r,m),dtype=np.int64)
    XX=np.eye(a,dtype=np.int64);YY=rng.integers(P,size=(a,b),dtype=np.int64);ZZ=rng.integers(P,size=(a,b),dtype=np.int64)
    # Choose distinct projective heads on both enlarged axes; independent x basis.
    YY[:,0]=1;YY[:,1]=np.arange(a);ZZ[:,0]=1;ZZ[:,1]=np.arange(a)*2+1
    rows=[(i,j,k) for i in range(a) for j in range(b) for k in range(b) if j<2 or k<2]
    I,J,K=np.array(rows).T;cols=[]
    for x,y,z in zip(XX,YY,ZZ):
        for i in range(a):cols.append((I==i)*y[J]*z[K])
        for j in range(b):cols.append((J==j)*x[I]*z[K])
        for k in range(b):cols.append((K==k)*x[I]*y[J])
    for x,y,z in zip(X,Y,Z):
        yp=np.r_[np.zeros(2,dtype=np.int64),y];zp=np.r_[np.zeros(2,dtype=np.int64),z]
        for j in range(2):cols.append((J==j)*x[I]*zp[K])
        for k in range(2):cols.append((K==k)*x[I]*yp[J])
    M=(np.asarray(cols,dtype=np.int64).T%P).astype('<u2').copy(order='C')
    with tempfile.NamedTemporaryFile() as f:
        M.tofile(f);f.flush();rank=int(subprocess.check_output([str(ROOT/'rank101'),str(M.shape[0]),str(M.shape[1]),f.name]))
    wit={'base':np.stack([X]*1).tolist()[0]} # full literal factor data
    wit={'base':[[x.tolist(),y.tolist(),z.tolist()] for x,y,z in zip(X,Y,Z)],'extra':[[x.tolist(),y.tolist(),z.tolist()] for x,y,z in zip(XX,YY,ZZ)]}
    return rank,len(rows),M.shape[1],wit
if __name__=='__main__':
    import sys
    path=ROOT/'witnesses.json'; out=json.loads(path.read_text())
    for m in map(int,sys.argv[1:]):
        a=7;r=(7*m*m+2*m+4)//(2*m+5)
        if any(x['kind']=='border' and x['args']==[a,m,r] for x in out):continue
        for seed in range(350,360):
            rr,tt,n,wit=border(a,m,r,seed);print('border GF101',(a,m,r),'seed',seed,'rank',rr,'/',tt,'columns',n,flush=True)
            if rr==tt:
                out.append({'kind':'border','args':[a,m,r],'seed':seed,'rank':rr,'target':tt,'witness':wit,'p':P});path.write_text(json.dumps(out,separators=(',',':'))+'\n');break
        else:raise RuntimeError(m)
    print('WITNESSES',len(out),hashlib.sha256(path.read_bytes()).hexdigest(),flush=True)
