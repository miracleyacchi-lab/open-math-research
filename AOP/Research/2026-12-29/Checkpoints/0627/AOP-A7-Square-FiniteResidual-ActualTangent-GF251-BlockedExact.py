import numpy as np, json, time, sys
P=251
def critical(a,b,c):
    N=a*b*c; D=a+b+c-2
    return N,D,N//D,(N+D-1)//D
def make_raw(a,b,c,seed):
    N,D,lo,hi=critical(a,b,c)
    state=seed & 0xffffffff
    def rv():
        nonlocal state
        state=(state*1664525+1013904223)&0xffffffff
        return 1+state%(P-1)
    marks=[dict(x=[1]+[rv() for _ in range(a-1)],y=[1]+[rv() for _ in range(b-1)],z=[1]+[rv() for _ in range(c-1)]) for _ in range(hi)]
    return dict(p=P,a=a,b=b,c=c,seed=seed,marks=marks)
def actual(raw):
    a,b,c=raw['a'],raw['b'],raw['c']
    N,D,lo,hi=critical(a,b,c)
    assert raw['p']==P and len(raw['marks'])==hi
    A=np.zeros((N,hi*D),dtype=np.float64)
    for g,R in enumerate(raw['marks']):
        x,y,z=[np.asarray(R[k],dtype=np.int64) for k in ('x','y','z')]
        assert len(x)==a and len(y)==b and len(z)==c and x[0]==y[0]==z[0]==1
        W=A[:,g*D:(g+1)*D].reshape(a,b,c,D)
        W[:,:,:,0]=(x[:,None,None]*y[None,:,None]*z[None,None,:])%P
        for i in range(1,a): W[i,:,:,i]=(y[:,None]*z[None,:])%P
        for j in range(1,b): W[:,j,:,a-1+j]=(x[:,None]*z[None,:])%P
        for k in range(1,c): W[:,:,k,a+b-2+k]=(x[:,None]*y[None,:])%P
    return A
def elim(raw,panel=48):
    A=actual(raw)
    N,D,lo,hi=critical(raw['a'],raw['b'],raw['c']); C=A.shape[1]
    perm=np.arange(N,dtype=np.int64); piv=[]; det=1; rank=0; lower=None
    def rec():
        return dict(rank=rank,rowIndices=perm[:rank].tolist(),colIndices=list(piv),pivotProduct=det)
    # Every float64 arithmetic operation on finite-field entries is exact integer:
    # panel product <= 48*250^2 = 3,000,000, far below 2^53.
    # Swapping order tracks pivot rows; product nonzero is det in selected pivot order.
    k=0
    while k<C and rank<N:
        if k==lo*D: lower=rec()
        end=min(k+panel,C)
        if k<lo*D<end: end=lo*D
        r0=rank; q=0; width=end-k; rows=N-r0
        W=A[r0:,k:end].copy()
        L=np.zeros((rows,width),dtype=np.float64)
        U=np.zeros((width,C-end),dtype=np.float64)
        for j in range(width):
            if q==rows: break
            nz=np.flatnonzero(W[q:,j])
            if not len(nz): continue
            t=q+int(nz[0]); i=r0+q; it=r0+t
            if t!=q:
                W[[q,t]]=W[[t,q]]
                L[[q,t]]=L[[t,q]]
                A[[i,it],end:]=A[[it,i],end:]
                perm[[i,it]]=perm[[it,i]]
            v=int(W[q,j]); assert v>0
            det=det*v%P; piv.append(k+j)
            if end<C:
                if q: U[q]=np.remainder(A[i,end:]-L[q,:q]@U[:q],P)
                else: U[q]=A[i,end:]
            if q+1<rows:
                f=np.remainder(W[q+1:,j]*pow(v,-1,P),P)
                L[q+1:,q]=f
                W[q+1:,j]=0
                if j+1<width:
                    W[q+1:,j+1:]=np.remainder(W[q+1:,j+1:]-f[:,None]*W[q,j+1:],P)
            q+=1; rank+=1
        if rank<N and end<C and q:
            A[rank:,end:]=np.remainder(A[rank:,end:]-L[q:,:q]@U[:q],P)
        k=end
    if lower is None: lower=rec()
    return dict(N=N,D=D,lo=lo,hi=hi,lower=lower,upper=rec())
if __name__=='__main__':
    for v in sys.argv[1:]:
        b=int(v)
        for trial in range(3):
            raw=make_raw(7,b,b,7120001+100*b+trial)
            start=time.time();e=elim(raw)
            print(json.dumps({'shape':[7,b,b],'seed':raw['seed'],'ms':round((time.time()-start)*1000),'lowerRank':e['lower']['rank'],'upperRank':e['upper']['rank'],'lowerDet':e['lower']['pivotProduct'],'upperDet':e['upper']['pivotProduct']}),file=sys.stderr,flush=True)
            if e['lower']['rank']==min(e['N'],e['lo']*e['D']) and e['upper']['rank']==e['N']:
                targets={'upper':e['upper']}
                if b in [7,8,9,10,11,13,15] and e['lo']<e['hi']: targets['lower']=e['lower']
                print(json.dumps(dict(raw=raw,N=e['N'],D=e['D'],lo=e['lo'],hi=e['hi'],targets=targets),separators=(',',':')),flush=True)
                break
        else: raise RuntimeError("no certificate")
