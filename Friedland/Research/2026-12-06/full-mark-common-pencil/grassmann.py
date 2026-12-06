"""Independent exact check of general full-mark Grassmann chart contraction.
The grouped W_h uses actual difference products; x has one shared coefficient per mark/row.
"""
import numpy as np
from modular import rank,null
from verify import row_pencils,rref_jac

def pivots_and_inv(A,p):
    k,l=A.shape;E=A.copy()%p;T=np.eye(k,dtype=np.int64);P=[];s=0
    for j in range(l):
        ids=np.flatnonzero(E[s:,j])
        if not len(ids):continue
        i=s+int(ids[0]);E[[s,i]]=E[[i,s]];T[[s,i]]=T[[i,s]]
        c=pow(int(E[s,j]),-1,p);E[s]=E[s]*c%p;T[s]=T[s]*c%p
        col=E[:,j].copy();col[s]=0;E=(E-col[:,None]*E[s])%p;T=(T-col[:,None]*T[s])%p
        P.append(j);s+=1
        if s==k:break
    assert s==k
    return P,T,E

def check(n,u,v,q,t,p,rng,literal):
    U,V=u-q,v-q;D=U*V;ell=D-q*(n+q-2);d=ell-t;assert d>0
    B=rng.integers(0,p,(q,n,U));C=rng.integers(0,p,(q,n,V))
    Y=rng.integers(0,p,(t,u));Z=rng.integers(0,p,(t,v));X=rng.integers(0,p,(n,t))
    blocks=[];same=0
    for h in range(n):
        L=row_pencils(B,C,h,p,n);assert len(L)==ell
        YY=(Y[:,q:]-Y[:,:q]@B[:,h])%p;ZZ=(Z[:,q:]-Z[:,:q]@C[:,h])%p
        E=np.einsum('ai,kij,aj->ak',YY,L,ZZ)%p
        P,T,N=pivots_and_inv(E,p);F=[j for j in range(ell) if j not in P]
        # canonical quotient dual basis: free nonpivot coords identity
        K0=np.zeros((d,ell),np.int64);K0[np.arange(d),F]=1;K0[:,P]=-N[:,F].T%p
        assert np.array_equal(K0,null(E,p))
        K=(K0@L.reshape(ell,-1)%p).reshape(d,U,V)
        M1=[];M2=[]
        for a in range(t):
            # direct annihilator derivative, actual full group coordinates
            f=K@ZZ[a]%p;g=YY[a]@K%p
            direct=np.column_stack((-f@B[:,h].T,f,-g@C[:,h].T,g))%p
            # derive d chart = A^{-1}(dE-dA*N) by independent row-coordinate formula;
            # contract at v = X_h E, i.e. normalized coordinates X_h A.
            f=L@ZZ[a]%p;g=YY[a]@L%p
            DA=np.column_stack((-f@B[:,h].T,f,-g@C[:,h].T,g))%p
            # each column gives derivative of row a of E only; expand explicitly.
            chart=np.empty((d,u+v),np.int64)
            for j in range(u+v):
                dot=np.zeros((t,ell),np.int64);dot[a]=DA[:,j]
                dchart=T@(dot[:,F]-dot[:,P]@N[:,F])%p
                chart[:,j]=(X[h]@E[:,P]@dchart)%p
            assert np.array_equal(chart,direct*X[h,a]%p)
            M1.append(direct*X[h,a]%p);M2.append(chart);same+=1
        assert np.array_equal(np.hstack(M1),np.hstack(M2));blocks.append(np.hstack(M1))
    R=rank(np.vstack(blocks),p);bound=n*u*v-n*d+R
    lit=None
    if literal:
        I=np.eye(n,dtype=np.int64);P=np.roll(I,1,axis=0)
        XX=[];YY=[];ZZ=[]
        for j in range(q):
            Tj=(I+2*j*P)%p;assert rank(Tj,p)==n
            for h in range(n):
                XX.append(Tj[:,h]);YY.append(np.r_[np.eye(q,dtype=np.int64)[j],B[j,h]]);ZZ.append(np.r_[np.eye(q,dtype=np.int64)[j],C[j,h]])
        XX.extend(X.T);YY.extend(Y);ZZ.extend(Z)
        lit=rank(rref_jac(np.array(XX),np.array(YY),np.array(ZZ),p),p);assert lit>=bound
    return d,R,same,bound,lit

def main():
    rng=np.random.default_rng(2026120611+1);cc=[]
    for u in range(3,9):
      for v in range(u,12):
       for n in range(v,min(16,(u-1)*(v-1))+1):
        s=u+v+n-2;r=(n*u*v+s-1)//s;q,t=divmod(r,n)
        if t>0 and (u-q)*(v-q)-q*(n+q-2)-t>0:cc.append((n,u,v,q,t))
    chosen=[cc[i] for i in np.linspace(0,len(cc)-1,25,dtype=int)]
    for p in (10007,10009):
        checks=full=0;retries=0;lits=0
        for i,case in enumerate(chosen):
            for attempt in range(3):
                try:d,R,S,B,L=check(*case,p,rng,literal=i<5);break
                except AssertionError as e:print('RETRY',p,case,str(e),flush=True);retries+=1
            else:raise AssertionError((p,case))
            checks+=S;full+=R==case[0]*d;lits+=L is not None
            print('CASE',p,case,'d',d,'residual rank',R,'literal bound',B,'literal',L,flush=True)
        print('SUMMARY',p,'cases',len(chosen),'exact derivative blocks',checks,'full',full,'literal',lits,'retries',retries,flush=True)
if __name__=='__main__':main()
