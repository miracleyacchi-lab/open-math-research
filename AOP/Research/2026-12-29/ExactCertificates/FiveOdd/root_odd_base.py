import json,numpy as np
x=json.load(open("odd_base.json"));p=x["modulus"];a,b,c=x["dims"];rows=[]
for u,v,w in x["points"]:
 for e in np.eye(a,dtype=int):rows.append(np.einsum('i,j,k->ijk',e,v,w).reshape(-1))
 for e in np.eye(b,dtype=int):rows.append(np.einsum('i,j,k->ijk',u,e,w).reshape(-1))
 for e in np.eye(c,dtype=int):rows.append(np.einsum('i,j,k->ijk',u,v,e).reshape(-1))
A=np.array(rows,dtype=np.int64)%p;r=0
for j in range(A.shape[1]):
 nz=np.flatnonzero(A[r:,j])
 if not len(nz):continue
 k=r+int(nz[0]);A[[r,k]]=A[[k,r]]
 A[r,j:]=A[r,j:]*pow(int(A[r,j]),-1,p)%p
 A[r+1:,j:]=(A[r+1:,j:]-A[r+1:,j,None]*A[r,j:])%p;r+=1
 if r==len(A):break
assert r==221==x['rank']==min(a*b*c,len(x['points'])*(a+b+c-2))
print('PASS true literal tangent (5,5,9) s13 rank221 GF1009 from fixed JSON')
