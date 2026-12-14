# Optimal odd-dimensional projective-frame core (paper proof)
Target: Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3. Scope 4<=a<=b<c<(a-1)(b-1), r=ceil(abc/(a+b+c-2)), grid D=2abc+1. Base 8d98198bf5af84fb90e1ce8e5ecb3d0c11e54f67; predecessor 30fb4aae83978f1d9e04583fd6a597683845d960 (only one intervening Erdos commit), even-frame and cross lemmas 5b261268fb75b42bfe4d970ef540886433207351. Official parent H3.R1.H1 proved, H3.R1.H2 open on live parent; PR186426 merged 2bebd586f54a0a8c17f33664078a15ab4026038f on 2026-12-11. No Lean/checker/submission. This is partial H3, not full closure.

## New unconditional core
For n=2m>=6, d=n-1, place n tangent points (e_i,f_i,z_i) with z_i=(w^(ik))_(0<=k<=n-2), w primitive n-th root. Marks are a projective frame by Vandermonde. Core conormal T_ij,k has zero diagonal and annihilates z_i,z_j in each off-diagonal cell. Its dimension is n(n-1)(d-2)=nd(n-3). We prove n(n-3) external rank-one third arms suffice, matching the dimension lower bound.

Expand T_ij,k=sum_(p,q) F_pqk w^(ip+jq). For t=p+q+k mod n, permitted (p,q) have p+q!=t+1 mod n because k=n-1 excluded. Transform row/column/diagonal mark equations: they are exactly incidence sums at each p, each q, and each p+q mod n in each t-sector, all zero. A genuine rank-one evaluation with x_p=(w^(-ip)/n)_i, y_q=(w^(-jq)/n)_j reads F_pqk for all k.

Keep 3n Fourier positions S of types x_i=(i,i), y_i=(i,i+1), z'_i=(i,i+2) for i<m, z'_i=(i,i+3) for i>=m (mod n). Each sum class has three positions. Read all n(n-3) pairs outside S. On S let weights X_i,Y_i,Z_i and A_j=Z_j,B_j=Z_(j+m), j mod m. Sum constraints give X_j+X_(j+m)=-A_(j-1), Y_j+Y_(j+m)=-B_(j-1). Paired row equations give A_j+B_j=A_(j-1)+B_(j-1); paired column equations give -A_(j-1)-B_(j-2)+A_(j-2)+B_(j-3)=0. Thus periodic second differences of A vanish, so A,B are constant. For A=B=0, rows give X_i=-Y_i, columns give Y_i=Y_(i-1), and paired sums give Y_i=0. Here are two solutions for (A,B)=(1,0) and (0,1), listed by i as (X_A,Y_A,X_B,Y_B):
- 0: (-1,0,1,-1)
- 1: (0,-1,0,0)
- 2..m-1: (0,-1,-1,1)
- m: (0,0,-1,0)
- m+1: (-1,1,0,-1)
- m+2..n-1: (-1,1,1,-2).
Z_i=A on first half, B on second. Substitution checks each row, column and sum: column i gets Z_(i-2) only if i-2 mod n<m and Z_(i-3) only if i-3 mod n>=m. These span the kernel. Deleting even sum 2j forces A=0, then B=0 except j=1 by the X_B values. Deleting odd sum 2j+1 forces B=0, then A=0 except j=0 by Y_A. Thus t=0 and t=1 have the only kernel lines A and B; all other sectors injective.

Explicit left functionals: for deleted sum s=1 or 2, row, column and sum weights R_i,C_i,D_j satisfy R_p+C_q+D_(p+q)=0 on all allowed S positions, by substitution in the three types above. Deleted D_s unused. For s=1:
R_0=0, R_i=n-3i for 1<=i<m, R_i=2n-3i for m<=i<n.
C_0=0,C_1=-3,C_i=n-3i for 2<=i<=m,C_(m+1)=2n-3(m+1),C_i=3n-3i for m+2<=i<n.
D_0=0,D_2=6-n,D_j=3j-2n for 3<=j<n.
For s=2:
R_0=0,R_i=i-n for 1<=i<n.
C_i=i for 0<=i<=m+1,C_i=i-n for m+2<=i<n.
D_0=0,D_1=-1,D_j=n-j for 3<=j<n.
By incidence, these weights on outside-S evaluations annihilate the original evaluation map. The s=1 weight at (n-1,1) is -n; s=2 at (1,0) is -n. Both positions are outside S, and the two functionals are in distinct t-sectors. The map is square with nullity two, so they span the cokernel dual.

Perturb ONLY two arms: (x_1+eps*x_0,y_0) and (x_(n-1)+eps*x_0,y_1) replace (x_1,y_0) and (x_(n-1),y_1). These remain rank one. They add eps F_00k and eps F_01k. The first sends A in t=0 to t=1 output k=0 with coefficient -1 times cokernel weight -n. The second sends B in t=1 to t=0 output k=0 with coefficient -1 times weight -n. Same-sector entries vanish because shifts are +/-1; the other shifted sectors have no cokernel. Induced kernel-to-cokernel map is [[0,n],[n,0]], determinant -n^2 !=0. Splitting domain and codomain along kernel/image, Schur complement gives nonzero eps^2 determinant coefficient; some eps makes the map invertible. This proves optimality for every odd d>=5, without a numerical certificate.

## Local/global integration
By the prior even-frame core, cross lemmas of both parities and optimal mixed-strip lemma, all d>=4 and n=kd+1<=min(a,b), k>=1, now have n full tangents plus t external third arms spanning iff dt>=dab-n(a+b+d-2). Partition into k-1 groups of size d and a special d+1 group. Each ordered cross rectangle has one d-group and other size >=d. Core/cross/corner dimensions divisible by d (special core n_local*(n_local-1)*(d-2)); combined mixed strip rounds only once. Polynomial open conditions in shared marks/evaluation factors intersect (product of nonzero minors). Prior n=kd holds for both parities; d=2,3 use earlier separate results.

For a chosen axis of length c, L=a+b-2,E=ab-r=kL+e, k>=1,0<e<L. Set D0=min(floor((a-1)/k),floor(L/e),c). If D0>=3 and c>=2, partition c into g=ceil(c/D0) lengths in [2,D0] (2g<=c), using kd+1 points in each length d. Hence r>=kc+ceil(c/D0) suffices with no parity restriction. Local conditions on same global x,y and block z have nonzero minors, so a shared witness exists; first/second variations stay in their block, third variations independent by block. Nonzero abc-square Jacobian minor has degree <=2abc, so grid 0..2abc suffices by repeated root counting. Permute axes. Example (6,6,20), r=24, four 5-blocks of six points. Unresolved: general residues n mod d other than 0,1; n>min(a,b); global allocation including (8,8,9). No complete arbitrary-c proof.

## Exact replay (integer incidence / finite-field elimination)
The following verifies the explicit identities and the actual perturbed Fourier-conjugated linear systems. Tests are regressions, not premises of the general proof.
```python
import numpy as np
P=1009
def data(n):
 m=n//2
 S=[(i,i) for i in range(n)]+[(i,(i+1)%n) for i in range(n)]+[(i,(i+2+(i>=m))%n) for i in range(n)]
 X1=[-1]+[0]*(m-1)+[0]+[-1]*(m-1)
 Y1=[0]+[-1]*(m-1)+[0]+[1]*(m-1)
 X2=[1,0]+[-1]*(m-2)+[-1,0]+[1]*(m-2)
 Y2=[-1,0]+[1]*(m-2)+[0,-1]+[-2]*(m-2)
 K=[X1+Y1+[1]*m+[0]*m,X2+Y2+[0]*m+[1]*m]
 R1=[0]+[n-3*i for i in range(1,m)]+[2*n-3*i for i in range(m,n)]
 C1=[0,-3]+[n-3*i for i in range(2,m+1)]+[2*n-3*(m+1)]+[3*n-3*i for i in range(m+2,n)]
 D1=[0,0,6-n]+[3*j-2*n for j in range(3,n)]
 R2=[0]+[i-n for i in range(1,n)]
 C2=list(range(m+2))+[i-n for i in range(m+2,n)]
 D2=[0,-1,0]+[n-j for j in range(3,n)]
 return S,K,[(R1,C1,D1),(R2,C2,D2)]
def rank(A):
 A=np.array(A,dtype=np.int64)%P;r=0
 for j in range(A.shape[1]):
  ii=np.flatnonzero(A[r:,j])
  if not len(ii):continue
  i=r+ii[0];A[[i,r]]=A[[r,i]];A[r]=A[r]*pow(int(A[r,j]),-1,P)%P
  A[r+1:]=(A[r+1:]-A[r+1:,j,None]*A[r])%P;r+=1
  if r==A.shape[0]:break
 return r
for n in range(6,202,2):
 S,K,L=data(n);assert len(S)==len(set(S))==3*n
 for s in range(n):
  idx=[j for j,e in enumerate(S) if sum(e)%n==s];assert len(idx)==3
  for v in K:assert sum(v[j] for j in idx)==0
  a,b,c=[(K[0][j],K[1][j]) for j in idx]
  r=int(any(x or y for x,y in [a,b,c]))+int(any(x*v-y*u for x,y in [a,b,c] for u,v in [a,b,c]));assert r==(1 if s in (1,2) else 2)
 for i in range(n):
  for v in K:
   assert sum(v[j] for j,e in enumerate(S) if e[0]==i)==0
   assert sum(v[j] for j,e in enumerate(S) if e[1]==i)==0
 for s,(R,C,D) in enumerate(L,1):
  for p,q in S:
   if (p+q)%n!=s:assert R[p]+C[q]+D[(p+q)%n]==0
 assert L[0][0][n-1]+L[0][1][1]+L[0][2][0]==-n
 assert L[1][0][1]+L[1][1][0]+L[1][2][1]==-n
for n in (6,8,10,12):
 S,K,L=data(n);extra=[(1,0),(n-1,1)];d=n-1
 cols=[(p,q,k) for p,q in S+extra for k in range(d)];lookup={x:i for i,x in enumerate(cols)}
 A=np.zeros((3*n*n+2*d,len(cols)),dtype=np.int64)
 for j,(p,q,k) in enumerate(cols):
  t=(p+q+k)%n;A[[3*n*t+p,3*n*t+n+q,3*n*t+2*n+(p+q)%n],j]=1
 for eps in (0,1,2):
  B=A.copy()
  for k in range(d):
   B[3*n*n+2*k,lookup[(1,0,k)]]=1;B[3*n*n+2*k,lookup[(0,0,k)]]=eps
   B[3*n*n+2*k+1,lookup[(n-1,1,k)]]=1;B[3*n*n+2*k+1,lookup[(0,1,k)]]=eps
  rk=rank(B);assert len(cols)-rk==(2 if eps==0 else 0)
  print(n,eps,rk,len(cols))
```
Observed exact integer checks 98 sizes n=6..200; modular rank for eps=0,1,2: n=6:98,100,100; n=8:180,182,182; n=10:286,288,288; n=12:416,418,418. These are reduced Fourier systems, not full original Jacobians. Initial larger dense regression timed out; reduced set ran successfully.

Coverage comparison (same selected conditions as predecessor; all axes, 4<=a<=b<=50, all strict c): 726620 total, old 113732, new 147258, additional 33526. Coverage not a full H3 completion measure. Algorithm: preserve previous 1/2/3 and even-block costs; add the new kc+ceil(c/D0) cost when D0>=3 and k>=1,e>0, minimize over all three axis choices. No exhaustive novelty audit. Sources: https://arxiv.org/abs/0805.3777 ; https://arxiv.org/abs/math/0607191 ; https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3 ; https://github.com/lefttosolve2/open-math-agents/pull/186426.
