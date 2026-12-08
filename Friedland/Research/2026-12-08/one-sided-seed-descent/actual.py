from recursive import solve
from scan import local_required
import numpy as np

def rank_rows(M,p):
    M=np.array(M,dtype=np.int64)%p;row=0
    for j in range(M.shape[1]):
        ids=np.flatnonzero(M[row:,j]);
        if not len(ids):continue
        i=row+ids[0]; M[[i,row]]=M[[row,i]]
        M[row,j:]=M[row,j:]*pow(int(M[row,j]),-1,p)%p
        M[row+1:,j:]=(M[row+1:,j:]-M[row+1:,j,None]*M[row,None,j:])%p
        row+=1
        if row==M.shape[0]:break
    return row

def tangent(factors,shape):
    a,b,c=shape;I,J,K=map(lambda n:np.eye(n,dtype=np.int64),shape);out=[]
    for x,y,z in factors:
        out.extend(np.einsum('ia,b,c->iabc',I,y,z).reshape(a,-1))
        out.extend(np.einsum('a,jb,c->jabc',x,J,z).reshape(b,-1))
        out.extend(np.einsum('a,b,kc->kabc',x,y,K).reshape(c,-1))
    return np.array(out)

def supported(shape,plan,seed):
    a,b,c=shape;rng=np.random.default_rng(seed);out=[];off=0
    for x,y,v,s in plan:
        for i in range(s):
            z=np.zeros(c,dtype=np.int64);z[off:off+v]=rng.integers(1,100,size=v)
            out.append((rng.integers(1,100,size=a),rng.integers(1,100,size=b),z))
        off+=v
    assert off==c
    return out

def main():
    # Fixed seed, no rank-based retries; entire original derivative, all three families.
    for i,dims in enumerate([(5,5,7),(5,5,8),(5,5,9),(5,6,6),(5,6,11),(5,8,9),(5,8,11),(7,8,8),(7,9,10),(8,8,9)]):
        result=solve(*dims)
        if not result or result==('base',):print('NO DESCENT',dims);continue
        shape,plan=result;r=local_required(*dims);assert sum(p[3] for p in plan)==r
        M=tangent(supported(shape,plan,20261208+i),shape)
        n=int(np.prod(shape));r1=rank_rows(M,1009);r2=rank_rows(M.T[::-1,::-1],1013)
        print(dims,'permuted',shape,'r',r,'blocks',[(v,s) for a,b,v,s in plan],'rank',r1,r2,'target',n,flush=True)
        assert r1==r2==n
if __name__=='__main__':main()
