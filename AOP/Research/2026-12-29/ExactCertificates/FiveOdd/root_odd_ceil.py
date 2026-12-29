import numpy as np,json
p=1009
for x in json.load(open('odd_ceil.json')):
 a,b,c=x['dims'];rows=[]
 for pt in x['points']:
  def w(v):return np.einsum('i,j,k->ijk',*v).reshape(-1)
  rows.append(w(pt))
  for i,d in enumerate((a,b,c)):
   for t in range(1,d):
    v=list(pt);v[i]=np.eye(d,dtype=int)[t];rows.append(w(v))
 A=np.array(rows,dtype=np.int64)[np.ix_(x['minorRows'],x['minorCols'])]%p
 det=1
 for j in range(len(A)):
  u=int(A[j,j]);assert u==x['pivots'][j]!=0
  det=det*u%p;A[j,j:]=A[j,j:]*pow(u,-1,p)%p
  A[j+1:,j:]=(A[j+1:,j:]-A[j+1:,j,None]*A[j,j:])%p
 assert det==x['det']
 print('PASS literal true ceiling',x['dims'],'r',x['r'],'rank',len(A),'det',det)
