# RECT-H3: normal-rank stratification and an all-c span cutoff

Target: Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3.
Status M (paper proof of necessary inequalities and a uniform noncontainment exclusion); C (integer regressions); O (full H3). No formal verification or upstream acceptance.

## 1. Setup

Over C take 4<=a<=b<c<(a-1)(b-1), L=a+b-2, r=ceil(abc/(L+c)), E=ab-r and h=r-c>0. The exact official statement asks for a surjective tangent sum at r triples with coordinates in {0,...,2abc}. A full complex Jacobian minor has degree <=2abc, so repeated univariate interpolation gives that grid if full rank is proved.

Choose independent general pair data (x_i,y_i) and general h by r Gale matrix Gamma. A defect is a nonzero tuple F=(F_i) of bilinear forms with F_i(x_j,y_j)=0 for all i,j, x_i^t F_i=0, F_i y_i=0 and Gamma F=0. Indeed Gamma spans the relation space of the general third vectors z_i; the tuple is exactly the evaluation of a common linear map C^c -> U, where U annihilates all radials. The generic projectivized kernel is an irreducible bundle over the maximal-rank open of the irreducible base. Permutation symmetry implies that the general tuple has a common matrix rank k>=1 and common normal rank t (defined below) at every label. Put P=span F_i, p=dim P<=c. Noncontainment means P is not contained in the rank-at-most-k determinantal variety. In this case p>=2. Necessarily k<a (and k<b), as each pair is nonzero and in the respective kernels.

Independently, choose a nonzero projective rank-k F_i (dimension m-1, m=k(a+b-k)). The own pair costs 2k, the r-1 other radial pairs cost one each because F_i is nonzero. Dominance over generic pairs implies m-1>=2k+r-1, or r<=k(L-k). This does not assume transversality of any collection of minors.

Let A=a-k, B=b-k, m=k(a+b-k). The normal map pi_i:P -> Bilin(ker F_i^t,ker F_i) is restriction, with common rank t. It has F_i in its kernel. The tangent of the rank-k determinantal locus is the kernel of this restriction in the whole matrix space, by the identity-block Schur complement. Thus 0<=t<=min(p-1,AB). In fact t<AB because all normal forms must vanish at the nonzero own pair.

## 2. Exact zero-fiber codimension Q

For a fixed rank-k matrix F, normalize to diag(I_k,0). Let Q be the codimension, within the irreducible rank<=k variety, of matrices whose lower right A by B block is zero. Then

Q = m - max_{0<=u<=min(k,B), 0<=w<=min(k,A), u+w<=k}
             [k^2+u(b-u)+w(a-w)-uw].                         (1)

Proof. Write G=(H,S;T,0) with u=rank S,w=rank T. Elimination gives rank G=u+w+rank(ker T -> C^k/im S) where the last map is induced by H. It is constrained to rank <=k-u-w. The induced block has dimensions (k-u) by (k-w), so its rank condition has codimension uw and the map from H to this block is surjective. S,T range over the respective fixed rank strata of dimensions u(b-u),w(a-w). This proves the exact maximum including zero ranks.

The expression being maximized increases on incrementing u or w whenever u+w<k and the respective cap allows it: the increment in u is (k-u-w-1)+(B-u)>0, and analogously in w. Hence if A+B<k the maximum occurs at u=B,w=A and Q=AB. Otherwise u+w=k and
Q=min_{max(0,k-B)<=w<=min(A,k)} [kA+w(b-a-k)+w^2].             (2)
This is a one-variable integer quadratic with explicit clipped vertex.

The following uniform estimates will be used:
1<=Q<=kA<=a^2/4, and m-Q<= (47/40)kb.                       (3)
Q>=1 since the zero fiber is a proper closed subset of the irreducible rank<=k variety (rank-one matrices with nonzero lower-right block exist). If A+B<k then B<k, giving Q=AB<=kA; otherwise w=max(0,k-B) in (2) gives Q<=kA. If A+B>=k, (2) gives Q>=kA-k^2/4, and 3k<=a+b<=2b; hence m-Q<=kb+k^2/4<=7kb/6<47kb/40. If A+B<k, put x=k/b,y=a/b. Then 1/2<x<y<=1, and
(m-Q)/b^2 = -y+2xy+2x-2x^2 <= 4x-2x^2-1 <=47x/40.
The final inequality follows from 80x^2-113x+40>0 (negative discriminant -31).

For any fixed normal block D (not necessarily zero), the dimension of its fiber in rank<=k is at most m-Q. Indeed take any irreducible component C_D of that fiber and close {(s,sG):s!=0,G in C_D} in A^1 times the affine rank variety. Its dimension is dim C_D+1 and it contains (0,0). The principal ideal theorem shows that its fiber over 0 has dimension at least dim C_D. That fiber is contained in the zero-block fiber, because the normal block is sD throughout the closure. This proves the bound even if nonzero fibers are reducible. Consequently the inverse image of any t-dimensional linear space of normal blocks has dimension <=min(m,m-Q+t).

## 3. Bilinear base-locus codimension

For t independent bilinear forms on vector spaces of dimensions A,B, assume their common projective zero locus is nonempty. Define
D(t)=min {i+j: 0<=i<A, 0<=j<B, iB+jA-ij>=t}.
Then every component of that locus has codimension at least D(t). In particular D(t)>=1 for t>0 and D(t)>=ceil(t/B) when A<=B.

Proof. For a component Z project to the first factor. Write its image dimension as A-1-i and its general fiber dimension as B-1-j. Its codimension is i+j. Choose A-i independent first vectors in the dense open of the projection with this fiber dimension; for each choose B-j independent second vectors in its fiber (a projective set of dimension d spans at least d+1 vector dimensions). The corresponding products are independent, by independence of the first vectors and then of the second vectors within each group. All t forms annihilate their span, so t<=(AB)-(A-i)(B-j)=iB+jA-ij. If t=AB there cannot be a nonzero pair. This uses only dimensions and not a genericity assertion about these restricted forms.

## 4. Normal-rank stratified necessary inequalities

Define V=p(m+c-p)-2rk. In a hypothetical general noncontained obstruction,

t=0: V>r-p+(p-1)Q.                                        (4)
t>=1: V>(r-p)t+r D(t)+(p-1-t) max(0,Q-t).                  (5)

For (5), choose F_1 and t other labelled forms with independent normal images at F_1; they are independent together with F_1 and can be extended to a labelled basis of P. The choices of index sets are finite, so do not cost parameters. The first t+1 rank-k forms cost <=(t+1)m. Each of the other p-1-t basis forms projects into the already chosen t-plane, costing at most min(m,m-Q+t) by section 2. Thus the ordered basis count is <=pm-(p-1-t)max(0,Q-t).

For fixed basis and P, each remaining F_i has rank k and normal rank t. Locally the (k+1)-minors in P have differential of rank t at that point (Schur complement), so every component of this stratum has dimension <=p-t. This is a dimension upper bound, not a claim that all minor equations are independent. The remaining r-p coefficient choices therefore cost <=(r-p)(p-t).

For each own pair, the two kernel constraints cost 2k, and all P-radials cost at least D(t) further within the product of kernels, by section 3. The independent choices of Gamma subject to Gamma F=0 cost h(r-p) instead of hr, since the F_i span p. Common projectivization saves one (the equations are homogeneous). The dimension relative to the base is at most
pm-(p-1-t)(Q-t)_+ + (r-p)(p-t) - r(2k+D(t)) - hp - 1
= V - (p-1-t)(Q-t)_+ - (r-p)t - rD(t) - 1.
Dominance requires this >=0. For t=0, all p-1 remaining basis forms lie in the zero-normal fiber, saving (p-1)Q. As P is not contained in rank<=k, a nonzero restricted minor cuts a proper locus of dimension <=p-1 for every remaining coefficient. Ignore extra radial constraints. The same count gives (4). The two inequalities are unconditional necessary tests on the noncontained branch, not a characterization of actual defects. The proof works with any permutation of the three axes after sorting the two matrix axes; the strict-order inequalities are only needed for section 5.

## 5. All-c cutoff (new)

Theorem. In the strict H3 range, a hypothetical generic noncontained obstruction must satisfy
a>=52 => p>a/2;
a>=504 => p>80 a^2/(141a+960).
There is no supplementary condition on b,c or on k or t. In particular, these are uniform in the full allowed c interval. They improve the earlier general rank cutoff p>(a-3)/3 for the noncontained branch, not for the whole problem.

First note a general consequence of (4),(5): if
r>=2p+Q-1 and p(m-Q+c)<=2rk,                               (6)
there is no such noncontained obstruction. In (5) replace D(t) by 1. The right side is
phi(t)=(r-p)t+r+(p-1-t)(Q-t)_+.
On the integer interval 1<=t<=min(p-1,Q), this is quadratic with positive successive difference r-2p+2-Q+2t. Beyond Q it increases linearly since r>c>=p. Thus phi(t)>=phi(1)=2r-p+(p-2)(Q-1). Subtracting from V gives
V-phi(1)=p(m-Q+c)-2rk-p^2+2Q+2p-2-2r<=0
under (6). For (4), subtract its right side:
p(m-Q+c)-2rk-p^2+Q+p-r<=0.
Both contradict the strict inequalities. This sufficiency test concerns exclusion of an obstruction, not surjectivity for a format without additional information about p.

To prove (6) under the displayed cutoffs, use r>=ab/3, k>=a/6 (from r<=k(L-k)<=2bk), and c/r<=1. In addition, r>=abc/(L+c) implies c/r<=(L+c)/(ab); from r<=K=k(L-k) it also gives c/r<=L/(ab-K) by solving c<=KL/(ab-K). Here ab-K=(a-k)(b-k)+2k. Since Q<=a^2/4, r-Q>=a^2/12, so r>=2p+Q-1 whenever a>=52 and p<=80a/141 (which includes both cutoff bounds).

It remains to upper-bound
H=a(m-Q+c)/(rk).
By (3), for c<=L one has
H<=141/40+4/k<=141/40+24/a.
For c>=L, r>=ab/2 and
H<=47/20+(a/k)(c/r).
If k>=5a/8 this is <=47/20+8/5=79/20<4.
If k<5a/8, then ab-K>=(a-k)(b-k)>=9ab/64, so c/r<=128/(9a); hence H<=47/20+256/(3a)<=4 for a>=52. The c<=L bound is also <=4 at a>=52. Thus p<=a/2 implies p(m-Q+c)<=2rk.

For the sharper result with a>=504, use k>=6a/7 in the long-axis case to get H<=47/20+7/6=211/60<141/40. Otherwise ab-K>=ab/49, so c/r<=98/a and H<=47/20+588/a<=211/60. With the short-axis case, H<=141/40+24/a always. The inequality p<=80a^2/(141a+960) now gives (6). This establishes both cutoffs analytically, with no finite enumeration or rank certificates in their proofs.

## 6. Sources and proof trace

Fixed starting commit 34897de2d784744a9fe09d7ad320a9c99d8de43f; comparison reported 107 additional commits at the first read. The official H3 and child H3.R1.H2 pages were fetched in this run. H3.R1.H1 proved; H3.R1.H2 open (excludes (a,c)=(4,b+1),(5,b+1), (4,2j,2j+2), (6,2j,2j+4)). PR #186426 is the checked reduction, listed merged on 2026-12-11. Exact target https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3 .

The earlier normal-zero block count and three alternatives are in fixed commit 402a5cfa0634d19d3fa939d119bc91af695eef16, gale-three-strata-rank-four/PROOF.md, blob 5f1eb9724fc0123366c2530a797d8470a62a8523. Prior primitive-alternating-exclusion/PROOF.md at the starting commit and uniform-high-rank-support-cutoff/{PROOF,PROJECTED}.md, uniform-high-rank-contact/PROOF.md at the starting commit were inspected. Their structural results are not assumed by the proof above. The shared ledger read at main had blob c76d6e8015cfdba6e9941829712628704e3f7f00; the trace and recent parallel residual, mixed-Hessian, bounded-filter, high-aspect, primitive-block and nonclustered-path records were inspected. In particular the parallel ledger reports the contained branch closed by analytic bounds and finite original-rank certificates; that entire dependency chain was not independently rechecked. The present noncontained results do not assume that closure, nor the previous H2 proofs.

Background: Friedland arXiv:0805.3777; Abo-Ottaviani-Peterson arXiv:math/0607191. Determinantal tangent formula is also proved by the elementary pivot/Schur complement used above. The novelty of this combination has not been exhaustively audited against all published literature or all parallel manuscripts.

## 7. Exact regression code and observed output (not proof)

```python
def q(a,b,k):
    A,B=a-k,b-k
    if A+B<k:return A*B
    lo,hi=max(0,k-B),min(A,k)
    w=max(lo,min(hi,(k+a-b)//2))
    return min(k*A+z*(b-a-k)+z*z for z in {w,min(hi,w+1)})
def q_brute(a,b,k):
    m=k*(a+b-k)
    return m-max(k*k+u*(b-u)+w*(a-w)-u*w
        for u in range(min(k,b-k)+1) for w in range(min(k-u,a-k)+1))
def d(A,B,t):
    return min((i+j for i in range(A) for j in range(B)
        if i*B+j*A-i*j>=t),default=A+B-1)
def crit(a,b,c):
    L=a+b-2
    return (a*b*c+L+c-1)//(L+c)
n=0
for a in range(2,25):
 for b in range(a,41):
  for k in range(1,a):
   Q=q(a,b,k);m=k*(a+b-k)
   assert Q==q_brute(a,b,k) and 1<=Q<=k*(a-k)
   assert 40*(m-Q)<=47*k*b
   n+=1
print(n)
n=0
for a in [52,53,60,96,100,200,503,504,505,1000,2000]:
 for b in sorted({a,a+1,2*a,10*a,100*a}):
  L=a+b-2
  for k in range(1,a):
   K=k*(L-k);m=K+2*k;Q=q(a,b,k)
   den=a*b-K;num=K*L
   if num<(b+1)*den:continue
   P=a//2 if a<504 else max(a//2,80*a*a//(141*a+960))
   assert a*b-3*(Q+2*P-1)>=0
   c=b+1
   assert P*(m-Q+c)*(L+c)<=2*k*a*b*c
   assert P*((m-Q)*den+num)<=2*k*K*den
   n+=2
print(n)
for a,b,c in [(5,6,7),(8,8,9),(10,10,11),(20,30,31),(10,50,75),(20,20,300),(50,100,150),(100,100,101)]:
 L=a+b-2;r=crit(a,b,c);E=a*b-r
 old=new=0
 for k in range(1,a):
  if r>k*(L-k):continue
  A,B=a-k,b-k;Q=q(a,b,k);m=k*(a+b-k)
  ds=[0]+[d(A,B,t) for t in range(1,min(c-1,A*B-1)+1)]
  for p in range(2,min(c,E-1)+1):
   V=p*(m+c-p)-2*r*k
   for t in range(1,min(p-1,A*B-1)+1):
    if V<=2*r-p:continue
    old+=1
    if V>(r-p)*t+r*ds[t]+(p-1-t)*max(0,Q-t):new+=1
 print((a,b,c),old,new,old-new)
```

Observed 6716 exact zero-fiber formula/bound checks; 34296 exact endpoint inequalities; selected format counts of hypothetical (p,k,t) in nonzero-normal case (old A, new, removed):
(5,6,7) 35 26 9
(8,8,9) 98 69 29
(10,10,11) 232 165 67
(20,30,31) 5227 3747 1480
(10,50,75) 10325 9721 604
(20,20,300) 264 243 21
(50,100,150) 301418 236137 65281
(100,100,101) 292625 175017 117608.
These are rank-stratum tuples, NOT new solved H3 formats. An initially overlarge exploratory Fraction endpoint loop timed out; replaced by the exact integer endpoint replay above. No new tensor rank experiment, Lean, upstream submission, third-party independent audit, or H2 modification.

Ledger M: normal-rank refined incidence for arbitrary permitted p,k,t; all-c exclusion of noncontained p<=a/2 for a>=52 and p<=80a^2/(141a+960) for a>=504. C: above regression. O: all remaining noncontained ranks including full p=c, general negative-path carry, and unrestricted H3. Next: use simultaneous normals at several independent basis forms to lower their joint fiber dimension, or combine (5) with the contact-plane estimates without assuming independence. The present argument only fixes one reference matrix in the basis count, so no unjustified pairwise-additive codimensions are charged.
