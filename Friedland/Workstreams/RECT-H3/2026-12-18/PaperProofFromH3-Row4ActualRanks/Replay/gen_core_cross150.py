import sympy as S
from math import lcm,gcd
from functools import reduce
from pathlib import Path
P=1009
seed=1
def rnd():
 global seed
 seed=seed*48271%2147483647
 return seed%P
def group(): return [([rnd() for _ in range(9)], rnd()) for l in range(6)]
src,tgt=group(),group()
def null(A):
 out=[]
 for q in S.Matrix(A).nullspace():
  d=lcm(*(x.q for x in q))
  row=[int(x*d) for x in q]
  g=reduce(gcd,row)
  out.append([a//g for a in row])
 return list(map(list,zip(*out)))
F=null([[int(v*y) for v in x] for x,y in tgt])
FS=null([[int(v*y) for v in x] for x,y in src])
def ridx():
 return [(0,i,d) for i in range(3) for d in range(3)]+[(1,i,0) for i in range(6)]+[(2,l,0) for l in range(6)]
def entry(row,l,d):
 tag,i,d0=row
 x,y=src[l]
 if tag==0: return x[6+i]*y*(d==d0)
 if tag==1: return x[i]*y*F[i][d]
 if tag==2: return (i==l)*sum(x[j]*F[j][d] for j in range(9))
A=[[entry(row,l,d) for l in range(6) for d in range(3)] for row in ridx()]
def inverse_rect(rows):
 # A has independent columns; return B with A^T B = I.
 T=[[x%P for x in row]+[int(i==j) for j in range(len(rows))]
     for i,row in enumerate(rows)]
 m,n=len(rows),len(rows[0])
 for j in range(n):
  i=next(i for i in range(j,m) if T[i][j])
  T[j],T[i]=T[i],T[j]
  inv=pow(T[j][j],-1,P)
  T[j]=[(a*inv)%P for a in T[j]]
  for i in range(m):
   if i==j: continue
   t=T[i][j]
   T[i]=[(a-t*b)%P for a,b in zip(T[i],T[j])]
 L=[row[n:] for row in T[:n]]
 assert all(sum(L[i][l]*rows[l][j] for l in range(m))%P==int(i==j)
            for i in range(n) for j in range(n))
 return list(map(list,zip(*L)))
B=inverse_rect(A)
def leanvec(x):
 if isinstance(x,list):return '!['+', '.join(map(leanvec,x))+']'
 return str(x) if x>=0 else f'({x})'
defs=[('Xsource150','Fin 6 → Fin 9 → ℤ',[x for x,y in src]),
      ('Ysource150','Fin 6 → ℤ',[y for x,y in src]),
      ('Xtarget150','Fin 6 → Fin 9 → ℤ',[x for x,y in tgt]),
      ('Ytarget150','Fin 6 → ℤ',[y for x,y in tgt]),
      ('Fsource150','Fin 9 → Fin 3 → ℤ',FS),
      ('Ftarget150','Fin 9 → Fin 3 → ℤ',F),
      ('CoefficientInv150','Fin 21 → Fin 18 → ZMod 1009',B)]
Path('SmallWideCoreCrossData150.lean').write_text(
 'import SmallWideCoreCotangent149\nimport ModularLift\n\nnamespace RectangularH3.FortyEight.SmallWide\n\n' +
 ''.join(f'def {nm} : {ty} :=\n  {leanvec(data)}\n\n' for nm,ty,data in defs) +
 'end RectangularH3.FortyEight.SmallWide\n')
print('source and target radial rank over Q:',*(S.Matrix([[xj*y for xj in x] for x,y in t]).rank() for t in (src,tgt)))
print('target F exact columns:',S.Matrix(F).rank(), 'ordered rank:',S.Matrix(A).rank())
additional=[
  ('SourceRadialInv150','Fin 9 → Fin 6 → ZMod 1009',inverse_rect([list(x) for x in zip(*[[a*y for a in x] for x,y in src])])),
  ('TargetRadialInv150','Fin 9 → Fin 6 → ZMod 1009',inverse_rect([list(x) for x in zip(*[[a*y for a in x] for x,y in tgt])])),
  ('SourceQuotientInv150','Fin 9 → Fin 3 → ZMod 1009',inverse_rect(FS)),
  ('TargetQuotientInv150','Fin 9 → Fin 3 → ZMod 1009',inverse_rect(F))]
Path('SmallWideCoreCrossChartData150.lean').write_text(
 'import SmallWideCoreCrossData150\n\nnamespace RectangularH3.FortyEight.SmallWide\n\n' +
 ''.join(f'def {nm} : {ty} :=\n  {leanvec(data)}\n\n' for nm,ty,data in additional) +
 'end RectangularH3.FortyEight.SmallWide\n')
