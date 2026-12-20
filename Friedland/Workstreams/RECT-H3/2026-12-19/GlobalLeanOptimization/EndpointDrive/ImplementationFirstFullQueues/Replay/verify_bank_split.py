"""Independent exact bank/hole audit for the pinned integer certificates."""
import json
import numpy as np
import argparse
from pathlib import Path
P=1009
def kernel_line(A):
    """One elimination on an r by r+1 bank: return checked kernel and omitted column."""
    m,n=A.shape
    B=A.copy()%P
    piv=[]
    for j in range(n):
        k=len(piv)
        if k==m: break
        non=np.flatnonzero(B[k:,j])
        if len(non)==0: continue
        h=k+int(non[0])
        B[[h,k]]=B[[k,h]]
        B[k,j:]=(B[k,j:]*pow(int(B[k,j]),-1,P))%P
        B[k+1:,j:]=(B[k+1:,j:]- B[k+1:,j:j+1]*B[k:k+1,j:])%P
        piv.append(j)
    assert len(piv)==m
    hole=(set(range(n))-set(piv)).pop()
    x=np.zeros(n,dtype=np.int64); x[hole]=1
    for i,j in reversed(list(enumerate(piv))):
        x[j]=-(B[i,j+1:]@x[j+1:])%P
    assert np.all((A@x)%P==0)
    return hole,x
def run(p):
    d=json.loads(p.read_text())
    M=np.zeros((2208,2208),dtype=np.int64)
    for i,j,z in d['entries']: M[i,j]=z
    assert not np.any(M[:1103,1104:]) and not np.any(M[1103:2206,:1104])
    a=A=M[:1103,:1104]; b=B=M[1103:2206,1104:]
    ha,ka=kernel_line(a); hb,kb=kernel_line(b)
    E=np.column_stack(((M[-2:,:1104] @ ka)%P,(M[-2:,1104:] @ kb)%P))
    det=int((E[0,0]*E[1,1]-E[0,1]*E[1,0])%P)
    assert det!=0
    data=dict(pair=d['block'],holes=[ha,hb],kernel_left=ka.tolist(),kernel_right=kb.tolist(),shared=E.tolist(),shared_det=det)
    (p.parent/('bank_'+p.name)).write_text(json.dumps(data,separators=(',',':'))+'\n')
    print(d['block'], 'holes',ha,hb, 'shared',E.tolist(),'det',det,flush=True)
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('files',nargs='+',type=Path)
    for p in a.parse_args().files: run(p)
