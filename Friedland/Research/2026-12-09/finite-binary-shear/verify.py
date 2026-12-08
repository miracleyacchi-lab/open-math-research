import numpy as np
from numba import njit
from itertools import product
from sympy import Matrix
@njit
def rank(M,p):
    M=M.copy()%p; h,w=M.shape;r=0
    for j in range(w):
        if r==h:break
        k=r
        while k<h and M[k,j]==0:k+=1
        if k==h:continue
        if k!=r:
            tmp=M[r].copy();M[r]=M[k];M[k]=tmp
        z=M[r,j];d=1;e=p-2
        while e:
            if e%2:d=d*z%p
            z=z*z%p;e//=2
        for l in range(j,w):M[r,l]=M[r,l]*d%p
        for k in range(r+1,h):
            z=M[k,j]
            if z:
                for l in range(j,w):M[k,l]=(M[k,l]-z*M[r,l])%p
        r+=1
    return r

def arithmetic():
    n=0;low=[]
    for a in range(15,257):
        reserve=max(0,a*(a-16)//24)
        for m in range(a,1025):
            D=a+2*m-2;r=(a*m*m+D-1)//D;p=m//2;q=m-p;t=r//2-reserve;k=t//a;d=3 if a%2 else 2
            assert 0<=2*k<=p and t-d*k>=p*q-k*(p+q)
            assert 2*r>=a*q
            n+=1
        if a==15:
            for m in (15,16,17):
                D=a+2*m-2;r=(a*m*m+D-1)//D;t=r//2;k=t//a;low.append((a,m,t,k,t+(m-3)*k-(m//2)*(m-m//2)))
    print('ARITHMETIC profiles',n,'reserve=max(0,floor(a(a-16)/24))', 'exceptions',low,flush=True)

def cross_det():
    w=np.array([[1,0],[0,1],[1,1]],dtype=np.int64);X=np.eye(3,dtype=np.int64);Y=np.array([[6,2,9],[9,0,1],[1,1,5]],dtype=np.int64);I=np.eye(2,dtype=np.int64)
    cols=[np.einsum('i,j,k->ijk',x,u,v).ravel() for x,u in zip(X,w) for v in I]+[np.einsum('i,j,k->ijk',x,v,u).ravel() for x,u in zip(Y,w) for v in I]
    det=int(Matrix(np.array(cols).T).det());assert det!=0
    print('CROSS integer determinant',det,flush=True)

def local_matrix(d,p,q,k):
    I=np.eye(d,dtype=np.int64);P=np.eye(p,dtype=np.int64);Q=np.eye(q,dtype=np.int64)
    W=np.array([[1,0],[0,1],[1,1]],dtype=np.int64)[:d];cols=[]
    def radial(y,z):cols.extend(np.einsum('i,j,k->ijk',x,y,z).ravel() for x in I)
    for h in range(k):
        X=(I+h*np.ones((d,d),dtype=np.int64)).T if d==3 else np.array([[1,2*h+1],[1,2*h+2]],dtype=np.int64)
        for x,w in zip(X,W):
            y=w@P[2*h:2*h+2];z=w@Q[2*h:2*h+2];radial(y,z)
            cols.extend(np.einsum('i,j,k->ijk',x,v,z).ravel() for v in P)
            cols.extend(np.einsum('i,j,k->ijk',x,y,v).ravel() for v in Q)
    for y in P[2*k:]:
        for z in Q[2*k:]:radial(y,z)
        for h in range(k):radial(y,Q[2*h]+2*Q[2*h+1])
    for z in Q[2*k:]:
        for h in range(k):radial(P[2*h]+2*P[2*h+1],z)
    return np.array(cols).T

def local_checks():
    n=0
    for d,k in product((2,3),range(1,5)):
        for u,v in product(range(3),repeat=2):
            p,q=2*k+u,2*k+v;M=local_matrix(d,p,q,k)
            for prime in (1009,1013):assert rank(M,prime)==d*p*q;n+=1
    print('LOCAL actual pair/triple marked spans',n,'PASS',flush=True)

if __name__=='__main__':
    arithmetic();cross_det();local_checks()
