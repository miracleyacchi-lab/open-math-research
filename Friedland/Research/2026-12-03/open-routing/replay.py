"""Independent elimination for the saved literal (unreduced) witnesses."""
from pathlib import Path
import numpy as np

def rank_mod(M,p):
    M=M.copy()%p; row=0
    for col in range(M.shape[1]):
        nz=np.flatnonzero(M[row:,col])
        if not len(nz): continue
        j=row+int(nz[0]);M[[row,j]]=M[[j,row]]
        v=pow(int(M[row,col]),-1,p)
        if row+1<len(M):
            coeff=M[row+1:,col]*v%p
            M[row+1:,col:]=(M[row+1:,col:]-coeff[:,None]*M[row,col:])%p
        row+=1
        if row==M.shape[0]:break
    return row

for path in sorted(Path('.').glob('literal_*.npz')):
    f=np.load(path);X,Y,Z=f['X'],f['Y'],f['Z'];p=int(f['p']);r,a=X.shape;b=Y.shape[1];c=Z.shape[1]
    J=np.zeros((r*(a+b+c),a*b*c),dtype=np.int64);i=0
    for x,y,z in zip(X,Y,Z):
        for u in range(a):
            A=J[i].reshape(a,b,c);A[u,:,:]=y[:,None]*z[None,:];i+=1
        for v in range(b):
            A=J[i].reshape(a,b,c);A[:,v,:]=x[:,None]*z[None,:];i+=1
        for w in range(c):
            A=J[i].reshape(a,b,c);A[:,:,w]=x[:,None]*y[None,:];i+=1
    got=rank_mod(J,p);assert got==a*b*c
    print(path.name,'rank',got,'target',a*b*c,flush=True)
