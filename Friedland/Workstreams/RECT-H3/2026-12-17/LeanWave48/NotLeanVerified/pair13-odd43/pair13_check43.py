"""Exact small inputs for two simultaneous stationary labels.
Python 3, no driver or search import. All rank and response tests are
over F_65537. Infinite extensions are proved separately in PROOF.md.
"""
from pathlib import Path
from hashlib import sha256
import json

P=65537
def ok(test):
 if not test:raise ArithmeticError('invalid two-owner certificate')
def dot(x,y):return sum(i*j for i,j in zip(x,y))%P
def digest(x):return sha256(json.dumps(x,separators=(',',':')).encode()).hexdigest()
def kernel(M):
 A=[[x%P for x in r] for r in M]
 m=len(A);n=m+2
 ok(all(len(r)==n for r in A))
 piv=[];free=[]
 for c in range(n):
  r=len(piv)
  t=next((i for i in range(r,m) if A[i][c]),None)
  if t is None:
   free.append(c);continue
  A[t],A[r]=A[r],A[t]
  inv=pow(A[r][c],-1,P);A[r]=[a*inv%P for a in A[r]]
  for i in range(r+1,m):
   if A[i][c]:
    coeff=A[i][c]
    A[i]=[(u-coeff*v)%P for u,v in zip(A[i],A[r])]
  piv.append(c)
 ok(len(piv)==m and len(free)==2)
 basis=[]
 for k in free:
  v=[int(i==k) for i in range(n)]
  for c,row in reversed(list(zip(piv,A))):
   v[c]=-dot(row,v)%P
  ok(all(dot(row,v)==0 for row in M));basis.append(v)
 return basis

def verify(d):
 a,q,H=d['a'],d['q'],d['H'];R=q-5
 E,K,X,V,Z,F=(d[k]for k in ['E','K','X','V','Z','free'])
 F=list(map(tuple,F))
 ok(a==13 and q==37 and q%2==1 and H==5 and H+5<=R and R+4<q)
 s=a-2;N=4*s+4
 D=sorted(set(E)|{1,q-1})
 ok(K==sorted(set(range(q))-set(D)))
 ok(len(E)==len(set(E))==a-4 and len(K)==q-s)
 ok(len(D)==s and all(H+2<=e and e+2<R for e in E))
 ok(set([0,2,q-2,H-1,H,H+1,R-1,R,R+1])<=set(K))
 ok(len(F)==len(set(F))==N)
 ok(all((e,k) in F for e in E for k in [2,q-2]))
 for W,side in [(X,len(E)),(V,q),(Z,q)]:
  ok(len(W)==2 and all(len(row)==side and all(0<v<P for v in row) for row in W))
 for i in [0,1]:
  ok(all(V[i][v]==1 for b in [H,R] for v in [b-1,b,b+1]))
 def band(x):return int(x>=H)+int(x>=R)
 for e,k in F:
  ok(e in E and k in K and k not in [H,R])
  for x in [e+k,e+k+1]:
   ok(x%q not in [H,R] and band(x%q)==band(k)+1-2*(x//q))
 zz=[[X[i][E.index(e)]*Z[i][k]*V[i][(e+k)%q]%P for e,k in F]for i in range(2)]
 def paired(i,bit,h):
  # Actual reconstructed paired coordinate, including its sign and denominator.
  gain=pow(Z[i][h]*V[i][(h-i+bit)%q],-1,P)
  return [x*((1-2*bit)*int((h-k)%q<e+i)-int(not bit and k==h))*gain%P
          for x,(e,k) in zip(zz[i],F)]
 rows=[]
 for i in [0,1]:
  for u in E:
   rows.append([x*int(e==u)for x,(e,k)in zip(zz[i],F)])
  for h in D:
   rows.append([x*int((h-k)%q<e+i) for x,(e,k)in zip(zz[i],F)])
  for bit in (0,1):
   total=[0]*N
   for k in K:
    alt=Z[1-i][k]*V[1-i][(k-i+bit)%q]
    total=[(w+alt*v)%P for w,v in zip(total,paired(i,bit,k))]
   rows.append(total)
 rows.extend([paired(0,0,2),paired(1,1,q-2)])
 ok(len(rows)==N-2)
 B=kernel(rows)
 def test(h,side):
  if h in K:
   if h==(2,q-2)[side]:return paired(1-side,1-side,h)
   return paired(side,side,h)
  k=(q-2,2)[side]
  if h==1:return paired(0,1,k)
  if h==q-1:return paired(1,0,k)
  ok(h in E)
  return [int((h,k)==pair) for pair in F]
 def det(x,y):
  u=test(x,0);v=test(y,1)
  return (dot(u,B[0])*dot(v,B[1])-dot(u,B[1])*dot(v,B[0]))%P
 extra=[(u,v) for c in (H,R) for u,v in [(c,c),(c,c-1),(c+1,c)]]
 minors=[det(h,(h-2)%q) for h in range(q)]+[det(*w) for w in extra]
 ok(len(minors)==q+6 and all(minors))
 print('a',a,'q',q,'ordinary',len(rows),N,'rank',len(rows),
       'nonzero paired determinants',len(minors),'sha256',digest([rows,B,minors]))
 return a,q

if __name__=='__main__':
 ok(all(P%i for i in range(2,257)))
 d=json.loads(Path(__file__).with_name('pair13seed43.json').read_bytes())
 ok(verify(d)==(13,37))
 print('PASS: one finite odd fixed-axis entrance; no assertion of Lean or of infinite replay.')
