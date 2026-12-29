#!/usr/bin/env python3
import itertools
P=101
POINTS=[[[88,85,29],[46,24,85],[61,25,88],[82,73,16]],[[91,4,68],[63,23,74],[7,87,10],[79,48,92]],[[60,87,24],[87,49,55],[37,69,73],[12,83,10]],[[45,78,58],[51,67,57],[9,72,58],[10,26,77]],[[93,83,36],[15,85,69],[84,49,45],[75,64,86]],[[71,83,77],[39,19,49],[52,28,34],[99,13,83]],[[33,99,18],[97,99,88],[28,76,96],[16,1,22]],[[65,98,68],[59,100,69],[18,85,44],[99,45,17]],[[72,8,39],[17,33,63],[77,55,45],[50,76,12]],[[86,26,70],[7,80,99],[23,15,93],[67,17,83]],[[3,61,27],[29,81,39],[99,26,5],[85,12,14]],[[86,59,92],[33,16,23],[65,15,72],[52,55,97]],[[18,41,76],[53,26,31],[44,82,57],[60,60,85]],[[31,29,67],[85,46,51],[76,99,6],[93,88,93]],[[79,5,78],[21,15,42],[91,66,8],[19,59,43]],[[53,63,59],[14,24,15],[21,27,51],[71,38,51]],[[4,57,40],[21,28,91],[37,7,86],[69,2,66]],[[44,43,55],[96,11,78],[2,76,98],[12,92,11]],[[14,83,48],[60,36,30],[2,88,73],[1,57,6]],[[98,35,52],[76,15,52],[69,74,88],[6,88,23]],[[83,54,20],[45,18,23],[12,88,62],[22,57,59]]]
DIMS=[3]*4
t=7
ROWS=list(itertools.product(range(3),repeat=4))
M=len(ROWS);L=8
def prod(xs):
 a=1
 for x in xs:a=a*x%P
 return a
def pure(p):return [prod(p[i][w[i]] for i in range(4)) for w in ROWS]
def deriv(p,i,j):return [prod(p[k][w[k]] for k in range(4) if k!=i) if w[i]==j else 0 for w in ROWS]
def tang(p):return [deriv(p,i,j) for i in range(4) for j in range(3)]
def rref(A):
 A=[[x%P for x in a] for a in A];r=0;pc=[]
 for j in range(len(A[0])):
  i=next((i for i in range(r,len(A)) if A[i][j]),None)
  if i is None:continue
  A[r],A[i]=A[i],A[r];h=pow(A[r][j],-1,P);A[r]=[x*h%P for x in A[r]]
  for i,row in enumerate(A):
   if i!=r and row[j]:A[i]=[(x-row[j]*y)%P for x,y in zip(row,A[r])]
  pc.append(j);r+=1
  if r==len(A):break
 return A,pc
def ker(A):
 R,pc=rref(A)
 assert len(pc)==77
 lookup={j:i for i,j in enumerate(pc)}
 return [[1 if j==f else (-R[lookup[j]][f])%P if j in lookup else 0 for j in range(M)] for f in range(M) if f not in lookup]
def dot(x,y):return sum(a*b for a,b in zip(x,y))%P
ANN=[]
for i in range(3):
 rows=[a for p in POINTS[i*t:(i+1)*t] for a in tang(p)]+[pure(p) for j,p in enumerate(POINTS) if j//t!=i]
 ns=ker(rows);assert len(ns)==4 and all(dot(a,row)==0 for a in ns for row in rows);ANN.append(ns)
u=POINTS[0]
X=[(i,j) for i in range(4) for j in range(1,3)]
v=[1,2,3,4,5,6,7,8]
chart=0
vel=[[0,0,0] for _ in range(4)]
for (i,j),z in zip(X,v):vel[i][j]=z
def jet(deg):
 return [sum(prod((vel[i] if i in S else u[i])[w[i]] for i in range(4)) for S in itertools.combinations(range(4),deg))%P for w in ROWS]
def djet(deg,k):
 i,j=X[k]
 return [sum(prod((vel[h] if h in S else u[h])[w[h]] for h in range(4) if h!=i) for S in itertools.combinations(range(4),deg) if i in S)%P if w[i]==j else 0 for w in ROWS]
assert all(dot(a,pure(u))==0 for ns in ANN for a in ns)
assert all(dot(a,deriv(u,i,j))==0 for a in ANN[0] for i,j in X)
stack=[]
for group,ns in enumerate(ANN):
 degree=2 if group==0 else 1
 lead=[dot(a,jet(degree)) for a in ns]
 radial=[dot(a,jet(degree+1)) for a in ns]
 dirs=[[dot(a,djet(degree,k)) for k in range(L) if k!=chart] for a in ns]
 pivot=next(i for i,z in enumerate(lead) if z)
 assert lead==[[3,77,84,91],[35,95,63,73],[3,90,65,1]][group]
 assert radial==[[74,88,47,0],[84,58,72,80],[65,61,93,88]][group]
 assert pivot==0
 print('group',group,'leading',lead,'radial',radial,'pivot',pivot)
 for i in range(4):
  if i!=pivot:
   stack.append([(lead[pivot]*x-lead[i]*y)%P for x,y in zip(dirs[i]+[radial[i]],dirs[pivot]+[radial[pivot]])])
drank=len(rref([r[:-1] for r in stack])[1]);rank=len(rref(stack)[1])
print('stack',stack)
print('direction rank',drank,'with radial',rank)
assert drank==7 and rank==8
for inds in itertools.combinations(range(9),8):
 A=[stack[i][:] for i in inds];det=1
 for j in range(8):
  i=next((i for i in range(j,8) if A[i][j]),None)
  if i is None:det=0;break
  if i!=j:A[i],A[j]=A[j],A[i];det=-det
  z=A[j][j];det=det*z%P;A[j]=[a*pow(z,-1,P)%P for a in A[j]]
  for i in range(j+1,8):
   h=A[i][j];A[i]=[(a-h*b)%P for a,b in zip(A[i],A[j])]
 if det%P:
  assert inds==tuple(range(8)) and det%P==47
  print('selected 8x8 rows',inds,'det',det%P);break
