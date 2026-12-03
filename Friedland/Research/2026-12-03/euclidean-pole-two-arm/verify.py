"""Core helpers used by rounded.py (extracted from executed verify.py)."""
import numpy as np
def rank(M,P):
    M=np.asarray(M,dtype=np.int64).copy()%P; h,w=M.shape; r=0; det=1
    for j in range(w):
        nz=np.flatnonzero(M[r:,j])
        if not len(nz): continue
        i=r+int(nz[0])
        if i!=r: M[[i,r]]=M[[r,i]];det=-det
        v=int(M[r,j]);det=det*v%P
        M[r,j:]=M[r,j:]*pow(v,-1,P)%P
        M[r+1:,j:]=(M[r+1:,j:]-M[r+1:,j,None]*M[r,None,j:])%P
        r+=1
        if r==h: break
    return r,det%P if h==w==r else 0
def matrix_from_pairs(a,u,t,mark,dummy,P):
    Iu=np.eye(u,dtype=np.int64);It=np.eye(t,dtype=np.int64)
    return np.column_stack([np.einsum('a,ui,z->auzi',x,Iu,z).reshape(a*u*t,u) for x,z in mark]+[np.einsum('a,u,zi->auzi',x,y,It).reshape(a*u*t,t) for x,y in dummy])%P
