"""Standalone exact replay of the three base certificates; standard library only."""
import json
from pathlib import Path

def rref(A,p):
    A=[[x%p for x in row] for row in A];n=len(A);m=len(A[0]);h=0;P=[]
    for j in range(m):
        i=next((i for i in range(h,n) if A[i][j]),None)
        if i is None:continue
        A[h],A[i]=A[i],A[h];t=pow(A[h][j],-1,p)
        A[h]=[x*t%p for x in A[h]]
        for i in range(n):
            if i!=h and A[i][j]:
                t=A[i][j];A[i]=[(x-t*y)%p for x,y in zip(A[i],A[h])]
        P.append(j);h+=1
        if h==n:break
    return A,P

def kernel(A,p):
    A,P=rref(A,p);m=len(A[0]);V=[]
    for j in range(m):
        if j in P:continue
        v=[0]*m;v[j]=1
        for i,k in enumerate(P):v[k]=-A[i][j]%p
        V.append(v)
    return V

def kron(x,z):return [a*b for a in x for b in z]

if __name__=='__main__':
    data=json.loads((Path(__file__).parent/'BASE_FACTORS.json').read_text())
    E=[[int(i==j) for j in range(4)] for i in range(4)]
    for p in (1009,1013):
        for s in (1,2,3):
            a=data[str(s)];X,Z=a['x'],a['z'];m=a['m'];D=16-m
            S=[kron(x,z) for x,z in zip(X,Z)];assert len(rref(S,p)[1])==m
            V=[];ranks=[]
            for x,z in zip(X[:(D+s-1)//s],Z):
                K=kernel(S+[kron(x,e) for e in E]+[kron(e,z) for e in E],p)
                assert len(K)==s;V.extend(K);ranks.append(len(rref(V,p)[1]))
            assert ranks==[min(D,j*s) for j in range(1,(D+s-1)//s+1)]
            print(p,s,m,D,ranks)
