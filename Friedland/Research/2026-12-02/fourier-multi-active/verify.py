"""Exact checks for the multi-active Fourier construction. Python + NumPy.
Uses independent flow equations, actual incidence matrices, and actual shifted derivative.
No floating-point numerical rank. --literal enables small actual untransformed Jacobians.
"""
import itertools, argparse
import numpy as np

def rr(M,p):
    A=np.array(M,dtype=np.int64,copy=True)%p; row=0; piv=[]
    for j in range(A.shape[1]):
        cand=np.flatnonzero(A[row:,j]);
        if not len(cand): continue
        i=row+int(cand[0]); A[[row,i]]=A[[i,row]];A[row]=A[row]*pow(int(A[row,j]),-1,p)%p
        ids=np.flatnonzero(A[:,j]);ids=ids[ids!=row];A[ids]=(A[ids]-A[ids,j,None]*A[row])%p
        piv.append(j);row+=1
        if row==A.shape[0]:break
    return A,piv

def rank(M,p):return len(rr(M,p)[1])
def kernel(M,p):
    R,P=rr(M,p);F=[i for i in range(R.shape[1]) if i not in P];K=np.zeros((R.shape[1],len(F)),np.int64)
    K[F,np.arange(len(F))]=1
    if P:K[P,:]=-R[:len(P),F]%p
    return K

def params(k,t,ds):
    L=1+k*t;h=1+L*(k-1);b=L+1+sum(ds);a=h+k;r=h*b
    assert len(ds)==k and min(ds)>=1 and h%k==0
    sets=[set(range(L+1)) for i in range(k)];pos=L+1
    for i in reversed(range(k)):
        sets[i].update(range(pos,pos+ds[i]));pos+=ds[i]
    assert pos==b
    A=list(range(h))+list(range(h,h+k));B=[h*j for j in range(b)]
    C=[h*v+g for g in range(h) for v in sorted(sets[g%k])];c=len(C)
    assert c==h//k*(a+b-2) and a*b*c==r*(a+b+c-2)
    assert c<=r and c<=(a-1)*(b-1)
    return L,h,b,A,B,C,sets

def modes(L,k,h,p):
    D=np.eye(h,dtype=np.int64)-np.roll(np.eye(h,dtype=np.int64),1,axis=0)
    V=[]
    for l in range(1,L+1):
        s=l*(k-1); V.append(D[:,:k-1]-np.roll(D[:,:k-1],s,axis=0))
    assert rank(np.concatenate(V,axis=1),p)==h-1
    return V

def flow_checks(k,t,ds,p):
    L,h,b,A,B,C,sets=params(k,t,ds);modes(L,k,h,p);n=0
    for w in range(h):
        for q in sorted(set((0,1,b-1))):
            # columns: active g expressed in x-residue coordinates u, and y index j.
            E=[(u,(q-v-int(u>w))%b) for u in range(k) for v in sets[((w-u)%h)%k]]
            M=np.zeros((k+b,len(E)),np.int64);N=np.zeros((k*(L+1)+b,len(E)),np.int64)
            for i,(u,j) in enumerate(E):
                M[u,i]=M[k+j,i]=1;N[k*(L+1)+j,i]=1
                for l in range(L+1):N[u*(L+1)+l,i]=pow(j,l,p)
            assert rank(M,p)==len(E)-(h-1),(k,t,ds,w,q)
            assert rank(N,p)==len(E),(k,t,ds,w,q)
            n+=1
    return n

def incidence(A,B,C,h,b,T):
    # Directly construct actual unperturbed Fourier incidence matrix at T.
    a,c=len(A),len(C);r=h*b;E=[]
    for i,x in enumerate(A):
        for jz,z in enumerate(C):
            rem=(T-x-z)%r
            if rem%h==0:E.append((i,a+rem//h,a+b+jz))
    E=np.array(E,dtype=np.int64);M=np.zeros((a+b+c,len(E)),np.int64)
    M[E.ravel(),np.repeat(np.arange(len(E)),3)]=1
    return M,E

def lam(A,B,C,h,T):
    a,b,c=map(len,(A,B,C));Q=np.zeros((h,a+b+c),np.int64)
    for i,x in enumerate(A):Q[x%h,i]=1
    for i,z in enumerate(C):Q[(T-z)%h,a+b+i]=-1
    return Q

def etas(b,L,p):
    result=[]
    for l in range(1,L+1):
        u=np.array([pow(j,l,p) for j in range(b)],np.int64);v=(b*u-u.sum())%p;eta=np.cumsum(v)%p
        assert np.array_equal((eta-np.roll(eta,1))%p,v);result.append(eta)
    return result

def actual_blocks(k,t,ds,p,all_weights=False):
    L,h,b,A,B,C,sets=params(k,t,ds);a,c=len(A),len(C);r=h*b;V=modes(L,k,h,p);eta=etas(b,L,p);count=0
    for T in (range(r) if all_weights else sorted(set([0,1,k-1,k,h-1,h,r-1]))):
        M,E=incidence(A,B,C,h,b,T);K=kernel(M,p);assert M.shape[1]==a+b+c-2 and K.shape[1]==h-1
        QQ=[]
        for l in range(1,L+1):
            s=l*(k-1);U=(T+s)%r;Q=lam(A,B,C,h,U);Mt,_=incidence(A,B,C,h,b,U);assert not np.any((Q@Mt)%p)
            P=np.zeros_like(M);vals=eta[l-1][E[:,1]-a]
            for i,(j,_,z) in enumerate(E):P[j,i]=P[z,i]=vals[i]
            D=Q@P@K%p;assert rank(np.concatenate((V[l-1],D),axis=1),p)==k-1
            QQ.append(D)
        assert rank(np.concatenate(QQ,axis=0),p)==h-1;count+=1
    return count

def literal(k,t,ds,p):
    import sympy as sp
    L,h,b,A,B,C,sets=params(k,t,ds);a,c=len(A),len(C);r=h*b;g=int(sp.primitive_root(p));root=pow(g,(p-1)//r,p)
    assert (p-1)%r==0 and pow(root,r,p)==1 and all(pow(root,r//j,p)!=1 for j in sp.factorint(r))
    eta=np.array(etas(b,L,p));J=np.zeros((a*b*c,r*(a+b+c)),np.int64);D=a+b+c
    for i in range(r):
        x,y,z=[np.array([pow(root,i*v,p) for v in ex],np.int64) for ex in (A,B,C)]
        y=y*(1+np.array([pow(root,i*l*(k-1),p) for l in range(1,L+1)])@eta)%p
        J[:,i*D:i*D+a]=np.einsum('il,j,k->ijkl',np.eye(a,dtype=np.int64),y,z).reshape(-1,a)%p
        J[:,i*D+a:i*D+a+b]=np.einsum('i,jl,k->ijkl',x,np.eye(b,dtype=np.int64),z).reshape(-1,b)%p
        J[:,i*D+a+b:(i+1)*D]=np.einsum('i,j,kl->ijkl',x,y,np.eye(c,dtype=np.int64)).reshape(-1,c)%p
    result=rank(J,p);assert result==a*b*c;return (a,b,c,r,p,result)

if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('--literal',action='store_true');args=parser.parse_args()
    N=F=0
    for k in range(2,6):
        for t in range(3):
            for ds in ([1]*k,[2]*k,list(range(1,k+1))):
                for p in (1009,1013):F+=flow_checks(k,t,ds,p);N+=1
    print('FLOW',N,'format/prime pairs',F,'weight checks; all exact ranks',flush=True)
    N=F=0
    for k,t,ds in [(2,0,[1,2]),(2,1,[1,3]),(3,0,[1,2,1]),(3,1,[1,1,2]),(3,1,[1,2,3]),(4,1,[1,1,1,2]),(3,2,[1,1,1])]:
        for p in (1009,1013):
            n=actual_blocks(k,t,ds,p,all_weights=(t==0 or (k==3 and t==1 and ds==[1,1,2])));F+=n;N+=1
            print('BLOCK',k,t,ds,p,n,'passed',flush=True)
    print('ACTUAL',N,'format/prime pairs',F,'source blocks; projected moment rank and target direction checked',flush=True)
    if args.literal:
        import sympy as sp
        for k,t,ds in [(2,0,[1,2]),(3,0,[1,1,2])]:
            r=params(k,t,ds)[1]*params(k,t,ds)[2];p=next(q*r+1 for q in range(1,1000) if q*r+1>100 and sp.isprime(q*r+1))
            print('LITERAL',literal(k,t,ds,p),flush=True)
