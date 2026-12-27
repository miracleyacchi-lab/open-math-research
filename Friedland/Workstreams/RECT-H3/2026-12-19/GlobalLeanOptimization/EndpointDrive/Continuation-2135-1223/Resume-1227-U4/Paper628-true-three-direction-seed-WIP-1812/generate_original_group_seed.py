"""V24 fixed sections 6.127–6.128. Original LCG seed; no search over shape
or changed point coordinates. Exact nullspaces after lifting integers;
select 3 actual relations and 3 actual annihilators modulo 101."""
import sympy as S, itertools as I, json, math
from pathlib import Path
P=Path(__file__).resolve().parent
s=1
def nxt():
 global s
 s=(1664525*s+1013904223)%(2**32)
 return s%101
xs=[];ys=[];zs=[];dy=[];dz=[]
for k in range(6):
 xs.append([nxt() for _ in range(3)])
 if k<3:
  ys.append([int(j==k) for j in range(5)]);zs.append(ys[-1].copy());dy.append([0]*5);dz.append([0]*5)
 else:
  ys.append([0]*3+[nxt() for _ in range(2)]);zs.append([0]*3+[nxt() for _ in range(2)])
  dy.append([nxt() for _ in range(3)]+[0]*2);dz.append([nxt() for _ in range(3)]+[0]*2)
rows=list(I.product(range(3),range(5),range(5)))
colT=[(k,t,j) for k in range(6) for t,d in enumerate([3,5,5]) for j in range(d)]
colU=[(k,t,j) for k in range(3,6) for t,ds in enumerate([range(3),range(3,5),range(3,5)]) for j in ds]
rowsU=list(I.product(range(3),range(3,5),range(3,5)))
def M0(row,col):
 i,j,l=row;k,t,v=col
 return (int(i==v)*ys[k][j]*zs[k][l] if t==0 else (xs[k][i]*int(j==v)*zs[k][l] if t==1 else xs[k][i]*ys[k][j]*int(l==v)))
def V0(row,col):
 i,j,l=row;k,t,v=col
 return (int(i==v)*(dy[k][j]*zs[k][l]+ys[k][j]*dz[k][l]) if t==0 else (xs[k][i]*int(j==v)*dz[k][l] if t==1 else xs[k][i]*dy[k][j]*int(l==v)))
M=S.Matrix([[M0(r,c) for c in colT] for r in rows])
U=S.Matrix([[M0(r,c) for c in colU] for r in rowsU])
V=S.Matrix([[V0(r,c) for c in colU] for r in rows])
def intprim(v):
 den=math.lcm(*[int(S.denom(x)) for x in v]); a=[int(den*x) for x in v]; d=math.gcd(*a);return S.Matrix([x//d for x in a])
# Actual supported six mixed block covectors. Each block is 3×1×2 or 3×2×1.
proj=[]
for j in range(3):
 for side in range(2):
  rr=[ind for ind,(_,y,z) in enumerate(rows) if (y==j and z>=3 if side==0 else y>=3 and z==j)]
  mm=M[rr,:]
  null=mm.T.nullspace()
  assert len(rr)==6 and len(null)==1,(j,side,len(null))
  v=intprim(null[0]);p=[0]*75
  for i,t in zip(rr,v):p[i]=int(t)
  proj.append(S.Matrix([p]))
ks=[intprim(v) for v in U.nullspace()]
assert len(ks)==9
Q=S.Matrix.vstack(*proj);K=S.Matrix.hstack(*ks)
D=Q*V*K
assert Q*M==S.zeros(6,78) and U*K==S.zeros(12,9)
chosen=None
for ii in I.combinations(range(6),3):
 for jj in I.combinations(range(9),3):
  small=D[list(ii),list(jj)]
  if int(small.det())%101:
   chosen=(ii,jj,small);break
 if chosen:break
assert chosen
ii,jj,small=chosen;QQ=Q[list(ii),:];KK=K[:,list(jj)]
assert QQ*M==S.zeros(3,78) and U*KK==S.zeros(12,3)
assert QQ*V*KK==small
# Additional original width2 x width2 off-diagonal: same LCG reset.
s=1; X2=[]; V2=[]
for k in range(6):
 X2.append([nxt() for _ in range(3)]);V2.append([nxt() for _ in range(2)])
W=S.Matrix([[(X2[k][i]*V2[k][y]*int(z==j) if k<3 else X2[k][i]*int(y==j)*V2[k][z]) for k in range(6) for j in range(2)] for i,y,z in I.product(range(3),range(2),range(2))])
# Diagnostic rank uses modular elimination, not a Lean receipt.
def modrank(A,p=101):
 v=[[int(x)%p for x in row] for row in A.tolist()];t=0
 for j in range(len(v[0])):
  k=next((k for k in range(t,len(v)) if v[k][j]),None)
  if k is None:continue
  v[t],v[k]=v[k],v[t];a=pow(v[t][j],-1,p);v[t]=[(x*a)%p for x in v[t]]
  for k in range(t+1,len(v)):
   a=v[k][j]
   if a:v[k]=[(x-a*y)%p for x,y in zip(v[k],v[t])]
  t+=1
  if t==len(v):break
 return t
assert modrank(M)==63 and modrank(U)==12 and modrank(S.BlockMatrix([[U,S.zeros(12,78)],[V,M]]).as_explicit())==78
assert int(W.det())%101!=0
jd=dict(xs=xs,ys=ys,zs=zs,doty=dy,dotz=dz,rows=rows,colsM=colT,colsU=colU,rowsU=rowsU,projection=QQ.tolist(),relations=KK.tolist(),derivativeThree=small.tolist(),derivativeDetMod101=int(small.det())%101,chosenProjection=list(ii),chosenRelation=list(jj),crossX=X2,crossV=V2,crossDetMod101=int(W.det())%101,diagnosticRanks=dict(M=63,U=12,combined=78,cross=12))
def intify(x):
 if isinstance(x,dict):return {k:intify(v) for k,v in x.items()}
 if isinstance(x,(list,tuple)):return [intify(v) for v in x]
 return int(x) if isinstance(x,S.Integer) else x
(P/'original-seed-and-three-exact-relations.json').write_text(json.dumps(intify(jd),indent=1)+'\n')
print('actual original inputs',xs,ys,zs,dy,dz)
print('chosen exact 3 independent quotient relations',ii,jj,'det modulo101',int(small.det())%101,'max rel digits',max(len(str(abs(x))) for x in KK),'max P',max(len(str(abs(x))) for x in QQ))
print('original cross width2 det mod101',int(W.det())%101)
