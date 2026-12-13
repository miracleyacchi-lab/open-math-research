"""Reconstruct all 19 minors by tensor products, independently of the pivot data."""
import ast, re
from pathlib import Path
import numpy as np
P=65537

def verify(A,label):
    n,m=A.shape
    assert n==m
    A=A.copy()%P
    det=1
    for j in range(n):
        candidates=np.flatnonzero(A[j:,j])
        assert len(candidates),(label,j)
        i=j+int(candidates[-1])
        if i!=j:
            A[[j,i]]=A[[i,j]]
            det=-det
        v=int(A[j,j])
        det=(det*v)%P
        scale=A[j+1:,j]*pow(v,-1,P)%P
        A[j+1:,j:]=(A[j+1:,j:]-np.outer(scale,A[j,j:]))%P
    assert 0<det<P
    print(label,n,'det',det)
    return det

def arrays(text):
    return [np.array(ast.literal_eval(x),dtype=np.int64) for x in re.findall(r'#(\[[^\]]*\])',text)]

def I(m): return np.eye(m,dtype=np.int64)
def ten(a,b,c):
    return np.kron(np.kron(a,b),c)

def ordinary(i):
    src=Path(f'Tile{i}.lean').read_text()
    b,c,r,s,e=map(int,src.split(f'def data{i} : Data ',1)[1].split(':=',1)[0].split())
    rx,ry,sx,sz,py,pz=arrays(src)
    kr,ks=map(int,re.search(rf'theorem tile{i} : respects (\d+) (\d+)',src).groups())
    for v,n,j,u in [(ry,r,b,kr),(sz,s,c,ks)]:
        for x,y in zip(*v.reshape(n,j).nonzero()):
            assert (x==y if u==0 else x//3==y//2 if u==1 else True)
    blocks=[ten(x,y,I(c)) for x,y in zip(rx.reshape(r,3),ry.reshape(r,b))]
    blocks+=[ten(x,I(b),z) for x,z in zip(sx.reshape(s,3),sz.reshape(s,c))]
    blocks+=[ten(I(3),y,z) for y,z in zip(py.reshape(e,b),pz.reshape(e,c))]
    return verify(np.vstack(blocks).T,'ordinary'+str(i))

def jet(i):
    src=Path('Cards.lean').read_text()
    piece=src.split(f'def data{i} : Data ',1)[1].split(f'def columns{i} ',1)[0]
    h,t,j,e,f,p=map(int,piece.split(':=',1)[0].split())
    m=h+2*j
    assert e==0 and h==t
    r=t+3*j
    X,Y,Z,dY,dZ,py,pz,unused,selected=arrays(piece)
    assert len(unused)==0
    blocks=[]
    for x,y,z in zip(X.reshape(r,3),(Y+dY).reshape(r,m),(Z+dZ).reshape(r,m)):
        blocks.extend([ten(I(3),y,z),ten(x,I(m),z),ten(x,y,I(m))])
    if f:
        assert f==3*h*h
        blocks.append(ten(I(3),I(m)[:h],I(m)[:h]))
    blocks+=[ten(I(3),y,z) for y,z in zip(py.reshape(p,m),pz.reshape(p,m))]
    return verify(np.vstack(blocks)[selected,:].T,'jet'+str(i))

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    assert all(P%i for i in range(2,257))
    assert all(ordinary(i) for i in range(7))
    assert all(jet(i) for i in range(12))
    print('ALL_OK',19,'mod',P)
