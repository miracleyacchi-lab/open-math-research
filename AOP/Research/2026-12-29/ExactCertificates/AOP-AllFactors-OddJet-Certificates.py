#!/usr/bin/env python3
"""Actual shared-site Hessian/cubic projective derivative rank certificates.

No search, no floating point or random data. Explicit integer base points are
replayed mod 101. See accompanying proof for characteristic-zero lifting
from the exact nominal A0/B0 dimension and pivot-normalized nullspace.
"""
import itertools
P=101

EXAMPLES = [
{
    "dims": [2,2,2,3],
    "t": 3,
    "j": 0,
    "v": [0,0,1,0,1],
    "points": [[[1,0],[2,1],[1,1],[0,4,0]],[[4,3],[1,0],[0,1],[1,4,4]],[[0,4],[1,4],[3,1],[3,4,2]],[[0,1],[3,2],[2,1],[1,2,0]],[[0,3],[0,2],[2,4],[2,0,3]],[[4,0],[3,0],[4,2],[4,2,4]]],
    "expected_Q": [42,98,71],
    "expected_L": [32,9,99],
    "target": 4,
    "expected_derivative": [[0,25,0,99,0],[57,15,0,3,0],[0,78,73,26,28],[0,12,77,94,24]]
},
{
    "dims": [2,2,2,2,2],
    "t": 4,
    "j": 0,
    "v": [1,3,0,4,4],
    "points": [[[3,2],[1,1],[3,4],[2,4],[2,3]],[[4,0],[1,0],[3,1],[1,2],[1,2]],[[4,4],[1,0],[4,0],[3,2],[1,0]],[[2,3],[1,4],[1,0],[0,1],[1,0]],[[2,2],[1,4],[0,4],[4,1],[3,0]],[[2,3],[1,0],[0,3],[0,3],[3,1]],[[1,0],[1,0],[3,3],[3,4],[2,4]],[[1,0],[3,2],[1,1],[1,0],[0,1]]],
    "expected_Q": [73,6,93,93],
    "expected_L": [0,45,12,83],
    "expected_Cubic": [26,53,68,37],
    "expected_QB": [2,31,92,92],
    "expected_stack": [[5,35,2,55,77],[3,91,5,12,21],[40,23,41,93,81],[94,0,10,71,90],[45,74,35,88,31],[51,49,75,33,52]],
    "target": 5
},
{
    "dims": [2,3,5,5],
    "t": 11,
    "j": 0,
    "v": [1,4,4,3,4,0,0,3,3,0,4],
    "points": [[[3,2],[1,1,3],[4,2,4,2,3],[4,0,1,0,3]],[[1,1],[2,1,2],[4,4,0,0,4],[0,3,2,1,0]],[[2,3],[1,4,0],[0,0,1,1,0],[2,2,1,4,0]],[[4,4],[1,3,0],[2,3,1,0,0],[3,0,3,3,1]],[[1,0],[1,0,3],[3,3,4,2,4],[0,0,3,2,1]],[[1,0],[0,0,1],[3,0,4,4,3],[4,0,1,1,3]],[[2,3],[3,3,0],[2,4,1,1,2],[3,2,4,3,2]],[[3,0],[1,4,1],[1,0,1,1,3],[1,0,1,4,4]],[[4,1],[3,2,0],[1,3,0,3,4],[1,4,3,3,2]],[[2,2],[0,1,4],[1,1,4,4,1],[3,0,0,4,4]],[[2,1],[3,2,2],[1,2,3,4,1],[0,2,4,4,3]],[[2,3],[3,1,0],[4,3,4,3,1],[3,1,3,2,0]],[[1,3],[3,4,3],[0,4,4,0,1],[3,3,2,2,4]],[[1,3],[0,1,1],[4,4,3,1,0],[4,4,3,0,1]],[[2,4],[0,4,4],[1,3,1,0,4],[2,4,4,1,3]],[[0,4],[4,0,1],[2,1,2,3,0],[3,0,2,0,2]],[[3,0],[4,2,3],[2,4,1,0,0],[2,3,2,1,3]],[[1,2],[1,0,0],[0,2,2,2,2],[0,1,0,3,0]],[[0,1],[2,4,2],[2,1,3,4,3],[3,2,4,4,2]],[[4,1],[1,0,2],[4,0,1,2,2],[2,2,2,2,2]],[[1,0],[2,4,2],[1,3,4,4,0],[2,1,2,3,4]],[[3,3],[1,0,1],[0,2,4,2,0],[1,3,3,0,4]]],
    "expected_Q": [45,11,31,4,27,62,95],
    "expected_L": [66,31,26,25,11,63,67],
    "expected_Cubic": [57,21,57,83,34,100,1],
    "expected_QB": [45,33,6,2,88,40,27],
    "expected_stack": [[45,33,42,100,69,69,71,54,17,85,15],[8,19,47,61,67,50,21,8,4,85,91],[49,52,100,38,91,61,21,3,85,58,73],[55,84,41,41,32,8,33,31,2,28,92],[39,26,6,74,75,31,0,6,70,25,57],[34,93,6,31,63,11,54,84,64,87,84],[37,88,3,86,86,13,52,63,22,72,76],[58,22,5,6,26,99,5,38,4,14,34],[71,38,22,91,32,88,68,75,67,7,17],[20,36,9,19,83,41,91,80,6,19,61],[83,60,26,35,81,8,95,55,35,18,7],[75,34,39,50,85,70,42,22,41,19,80]],
    "target": 11
}
]

def prod(xs):
 a=1
 for x in xs:a=a*x%P
 return a

def rref(A):
 A=[[x%P for x in row] for row in A]
 r=0; pc=[]
 for j in range(len(A[0])):
  piv=next((i for i in range(r,len(A)) if A[i][j]),None)
  if piv is None:continue
  A[r],A[piv]=A[piv],A[r]
  h=pow(A[r][j],-1,P); A[r]=[x*h%P for x in A[r]]
  for i,row in enumerate(A):
   if i!=r and row[j]:
    A[i]=[(a-row[j]*b)%P for a,b in zip(row,A[r])]
  pc.append(j);r+=1
  if r==len(A):break
 return A,pc

def ker(A):
 R,pc=rref(A)
 return [[1 if j==i else -R[pc.index(j)][i]%P if j in pc else 0 for j in range(len(A[0]))] for i in range(len(A[0])) if i not in pc]

def dot(a,b):return sum(x*y for x,y in zip(a,b))%P



def check(c):
 dims,t,pts=c["dims"],c["t"],c["points"]
 assert len(pts)==2*t
 assert all(len(p)==len(dims) and all(len(x)==d and any(x) for x,d in zip(p,dims)) for p in pts)
 rows=list(itertools.product(*map(range,dims)))
 def pure(x): return [prod(x[i][v] for i,v in enumerate(w)) for w in rows]
 def deriv(x,k,j):
  return [prod(x[i][v] for i,v in enumerate(w) if i!=k) if w[k]==j else 0 for w in rows]
 def tang(x):return [deriv(x,k,j) for k,d in enumerate(dims) for j in range(d)]
 AA=[a for p in pts[:t] for a in tang(p)]+[pure(p) for p in pts[t:]]
 BB=[a for p in pts[t:] for a in tang(p)]+[pure(p) for p in pts[:t]]
 NA,NB=ker(AA),ker(BB)
 L=sum(d-1 for d in dims);M=len(rows);q=M-t*(L+2)-1
 assert len(NA)==len(NB)==q+1
 assert len(AA[0])-(q+1)==t*(L+2)
 for a in NA:
  assert all(dot(row,a)==0 for row in AA)
 for b in NB:
  assert all(dot(row,b)==0 for row in BB)
 p=pts[c["j"]]
 piv=[next(i for i,y in enumerate(z) if y) for z in p]
 X=[(k,j) for k,d in enumerate(dims) for j in range(d) if j!=piv[k]]
 v=c["v"]
 chart_index=next(i for i,w in enumerate(v) if w==1)
 assert all(dot(a,pure(p))==0 for a in NA+NB)
 assert all(dot(a,deriv(p,k,j))==0 for a in NA for k,j in X)
 def Hterm(i,j):
  k,a=X[i]; s,b=X[j]
  if k==s:return [0]*M
  return [prod(p[u][w[u]] for u in range(len(dims)) if u not in [k,s]) if w[k]==a and w[s]==b else 0 for w in rows]
 hterm=[[Hterm(i,j) for j in range(L)] for i in range(L)]
 C=[[dot(b,deriv(p,k,a)) for k,a in X] for b in NB]
 H=[[[dot(a,hterm[i][j]) for j in range(L)] for i in range(L)] for a in NA]
 HH=[[[dot(b,hterm[i][j]) for j in range(L)] for i in range(L)] for b in NB]
 def Q(v,H):return [sum(v[i]*v[j]*h[i][j] for j in range(L) for i in range(j))%P for h in H]
 def dQ(v,H):return [[dot(row,v) for row in h] for h in H]
 y,z=Q(v,H),[dot(a,v) for a in C]
 assert y==c["expected_Q"] and z==c["expected_L"]
 a,b=next(i for i,w in enumerate(y) if w),next(i for i,w in enumerate(z) if w)
 Hq=dQ(v,H)
 vel=[[0]*d for d in dims]
 for (k,j),value in zip(X,v): vel[k][j]=value
 subs=list(itertools.combinations(range(len(dims)),3))
 ct=[sum(prod((vel[u] if u in I else p[u])[w[u]] for u in range(len(dims))) for I in subs)%P for w in rows]
 radialA=[dot(x,ct) for x in NA];radialB=Q(v,HH)
 if "expected_Cubic" in c:
  assert radialA==c["expected_Cubic"] and radialB==c["expected_QB"]
 direction=[[(y[a]*w-Hq[a][j]*y[i])%P for j,w in enumerate(row)] for i,row in enumerate(Hq) if i!=a]+[[(z[b]*w-C[b][j]*z[i])%P for j,w in enumerate(row)] for i,row in enumerate(C) if i!=b]
 if "expected_derivative" in c: assert direction==c["expected_derivative"]
 radial=[(y[a]*radialA[i]-y[i]*radialA[a])%P for i in range(q+1) if i!=a]+[(z[b]*radialB[i]-z[i]*radialB[b])%P for i in range(q+1) if i!=b]
 stack=[row[:chart_index]+row[chart_index+1:]+[e] for row,e in zip(direction,radial)]
 if "expected_stack" in c: assert stack==c["expected_stack"]
 r_dir=len(rref(direction)[1]); r_all=len(rref(stack)[1])
 assert c["target"]==min(L,2*q)==r_all
 # Certify a concrete nonzero selected minor from the row/column pivots.
 _,cols=rref(stack); _,ris=rref([[row[j] for row in stack] for j in cols])
 minor=[[stack[i][j] for j in cols] for i in ris]
 def det(A):
  A=[row[:] for row in A]; ans=1
  for j in range(len(A)):
   i=next(i for i in range(j,len(A)) if A[i][j]%P)
   if i!=j: A[i],A[j]=A[j],A[i];ans=-ans
   g=A[j][j]%P;ans=ans*g%P
   for i in range(j+1,len(A)):
    h=A[i][j]*pow(g,-1,P)%P
    for l in range(j,len(A)): A[i][l]=(A[i][l]-h*A[j][l])%P
  return ans%P
 residue=det(minor)
 assert residue!=0
 print("Root", [2]+dims, "rank",2*t+1,"A0/B0",t*(L+2),"direction",r_dir,"with radial",r_all,"minor rows",ris,"cols",cols,"detmod",residue)

if __name__=="__main__":
 for c in EXAMPLES: check(c)
