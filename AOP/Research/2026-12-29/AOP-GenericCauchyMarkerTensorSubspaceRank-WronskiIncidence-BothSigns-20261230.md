# Generic equal-size marker subspace tensor rank via Cauchy principal parts and Wronski incidence

30 December 2026 JST. **New standalone mathematical theorem, independent audit required.** This solves the linear marker rank problem encountered when attempting a role-free extreme AOP construction. It does not by itself solve actual full tangent rank: physical reserve/core-arm coupling remains separate, explicitly noted below. No H3 Lean restart.
 
## 1. Exact statement
 
Let B be complex vector space dim m≥1, M≥2 mode count, integer 0<L<m. Let d,n≥1, and suppose
  M (L/m) (1−L/m) > 1.
Choose independent generic L-dimensional subspaces L_α⊂B, α=1..M. Choose distinct complex evaluation nodes t_i (i=1..n) and distinct poles u_α disjoint all t_i. Assume n≥d (the use case n/d≈fixed k≥2; when n<d, use full evaluation span and separate simple argument below). Let Z have rows (t_i^j)_{i=1}^n, j=0..d−1, row span V0. Set actual diagonal coefficients a_{iα}=(t_i−uα)^(−d), and V_α=diag(a_{iα}) V0⊂C^n. Then
  dim Σ_{α=1}^M L_α⊗V_α = min(m n, M L d).
No generic arbitrary Vα assumption. Exact finite-dimensional proof uses a polynomial jet lemma. a coefficients nonzero, n≥d true Vα dim d. Thus for generic independent scalar a_iα and generic d×n Z the same max rank holds by this single specialization. Matrix entries actual L basis coefficient × a_iα × z_ij. No reduced residue, coprimality or width condition. If n<d then Vandermonde span V0=C^n, Vα=C^n, sum dimension min(m,ML)*n = m n (ML>m from hypothesis), expected min(m n,M L d) =m n; trivial. 
 
This answers a restricted but general two-fiber marker rank family, not whole AOP. In k fixed marker design q0=k m+s0, choose M≥2k+1 coprime k, L=q0/M integral by selecting m or bank size with congruence. Then x=q0/(M m) close (k+θ)/M, 0≤θ≤1, M x(1−x)>1 if k≥2 and M≥2k+1: min k(1−(k+1)/(2k+1))=k²/(2k+1) is >1 for k≥3, for k2 refine exact endpoints M=5, x∈[.4,.6], Mx(1−x)≥1.2>1 (or use M=2k+3 coprime adjustment). Any fixed M coprime k and sufficiently large e.g. choose prime M>2(k+1) gives M x(1−x)=(k+θ)(1−(k+θ)/M)>1 for k≥2, since latter factor>1/2. Exact gate stated, no extrapolation when equality.
 
## 2. Polynomial jet no-kernel lemma
 
Let H_h=C[t]_{<h} dimension h (h≤0 trivial zero). Choose distinct uα. For polynomial vector G(t)∈B⊗H_h impose that its order-d jet at uα belongs to L_α (i.e. every coefficient of (t−uα)^j for 0≤j<d lies in L_α; if degree<h<d higher coefficients zero). Let c=m−L, x=L/m. Claim generic Lα give only G=0 if
  h ≤ M c d/m,   M x(1−x)>1.
This proves no-kernel also when inequality strict. 
 
### 2.1 Exact row-space stratum dimension via Wronski
 
Take nonzero G rank r as m×h coefficient matrix, 1≤r≤min(m,h). Its row space R⊂H_h dimension r. Let rα be rank of evaluation jet R→C[t]/(t−uα)^d (0≤rα≤min(r,d)), ℓα=r−rα dim of R intersecting (t−uα)^d H_{h−d}, with zero subspace if h<d. Jet vector image of G in B has dimension same rα by rank-r coefficient map.
 
Dimension of possible R with these conditions is ≤
  r(h−r) − Σ (r−rα)(d−rα),
or empty if RHS negative. Here is self-contained argument, no need to assume transversality of arbitrary flags. For any r-plane R of polys, its Wronskian det of derivatives of a basis is nonzero (char0), and degree≤r(h−r): use basis with distinct degrees ≤h−1 and subtract derivative row orders. Wronski polynomial coefficients depend linearly on Plücker coords by determinant expansion. Hence map Gr(r,H_h)→P^{r(h−r)} is morphism with pullback O(1) the Plücker ample O(1), since no zero Wronskian. It has finite fibers: a positive-dimensional projective fiber contains a curve, restriction of ample O(1) has positive degree on curve, contradicts pullback from constant map degree0. Properness then quasi-finite ⇒ finite (or dimension inequality by finite fibers). At uα choose basis with distinct vanishing orders a1<...<ar by Gaussian elimination of Taylor coefficients. Last ℓα orders≥d, so Σ(a_i−(i−1))≥ℓα(d−r+ℓα)=(r−rα)(d−rα). Leading Wronskian coefficient nonzero for distinct leading orders by Vandermonde in a_i (falling-factorial determinant), hence Wronski vanishing at least this. Mandatory ℓ≥r−d ensures nonnegative formula. Distinct poles put all such multiplicities as independent linear conditions on Wronski polynomial. Projective polynomial subspace dimension at most r(h−r)−sum, and finite fibers give claimed bound. (This is elementary dimensional-transversality consequence of classical Wronski; no MTV stronger reality theorem required.)
 
### 2.2 Actual image-space stratum and incidence
 
Image K⊂B dim r. Jet image of G at α is rα-dimensional inside K∩Lα. For independent generic Lα, feasibility requires
  Σ rα(c−r+rα) ≤ r(m−r).
Indeed fixed K, Schubert condition dim(K∩Lα)≥rα on Gr(L,m) has codim rα(c−r+rα) if rα≥max(0,r−c), else codim0 (so always ≥ displayed, even negative). Standard elementary Grassmann dimension: choose rα-subspace in K then L containing it, dimension ≤rα(r−rα)+(L−rα)(m−L), codim computed; if dimension condition automatic use0. Independent α choices and K dimension r(m−r), if total greater no generic L tuple satisfies. This necessary inequality sufficient for dimension calculation even if some terms negative.
 
For row stratum R of dimension at most above, its rank-r coefficient map R*→B (injective) has mr parameters. Projectivize nonzero G, subtract1. For fixed G, demanding Lα contain its rα-dimensional jet image imposes codim c rα across generic Lα (choose planes containing fixed subspace, elementary dimension). So bad incidence dimension over all Lα parameters at most
  r(h−r)+mr−1 − Σ[(r−rα)(d−rα)+c rα].
It suffices sum≥r(h−r)+mr for each feasible r,rα. We use actual image feasibility above as well as row-space bound; if either infeasible, generic L no bad G already. 
 
### 2.3 Exact scalar inequality for feasible strata
 
Set u=average rα, θ=u/r. Jensen's inequality applies to all three quadratics f1(v)=(r−v)(d−v), f2(v)=v(c−r+v), f3=f1+c v (all convex with quadratic coefficient1). Thus row/image feasibility imply
  M(r−u)(d−u) ≤ r(h−r) ≤ r(M c d/m−r),
  M u(c−r+u) ≤ r(m−r).
Let A=M θ(1−θ)−1. Divide r>0 and rearrange:
  M d(x−θ) ≤ r A,
  M c θ−m ≤ r A.
If A≤0, first θ≥x, second θ≤1/[M(1−x)], impossible because M x(1−x)>1. Thus A>0, 0<θ<1. Using r≤m second gives θ≤x: M cθ−m≤m A reduces θ(θ−x)≤0. Using r≤h≤M(1−x)d first gives θ≥1/[M(1−x)], because
  (1−x)A − (x−θ) = (1−θ)(M(1−x)θ−1) ≥0.
Also r θ=u≤d since each jet rank≤d. Therefore r≤min(m,d/θ). 
 
We need
  M[(r−u)(d−u)+cu] − r(h−r)−mr≥0.
Divide r and replace h by its allowed upper bound M(1−x)d. Lower bound becomes exactly
  F = M d(x−θ)+M cθ−m−r A.
As A>0, evaluate at largest allowed r:
* If d≥m θ, use r≤m. Then
  F≥M(x−θ)(d−mθ)≥0.
* If d<m θ, use r≤d/θ. Then
  F≥(M(1−x)θ−1)(m−d/θ)≥0.
Both exact. Hence by convex f3 actual sum ≥ needed. Strict projective−1 in incidence makes bad locus dimension lower than parameter space. Finitely many integer ranks r,rα, union proper; generic L no nonzero G. No asymptotic or approximate inequality.
 
## 3. Actual Cauchy marker rank BOTH signs
 
When n≥d, vectors Vα are evaluations of rational principal parts span {(t−uα)^(-j):j=1..d}; since numerator polynomials degree<d and denominator(t−uα)^d, exactly diag(aα) row Vandermonde. Rational vector sum (F(t)=Σ P_alpha(t)/(t−uα)^d), deg Pα<d coefficients in Lα, parametrizes direct sum input. Distinct poles make principal part decomposition injective as rational functions.
 
**Column-domain independent sign.** If n m≥M L d, need injectivity of evaluation F(t_i). If evaluates zero, multiply common denom D0(t)=prod(t−uα)^d degree Md; numerator vector H(t) degree<Md vanishes at n distinct t_i, hence H=Q(t)G(t), Q=prod(t−t_i), deg G<Md−n=h. At pole uα, Pα remainder of F principal part determined by order-d jet of H divided by product other nonzero pole denominators; also Q nonzero at u. Thus principal part coefficients in Lα iff G order-d jet in Lα (multiplication by scalar unit in truncated local ring preserves vector coefficient subspace both ways). h=Md−n≤M(m−L)d/m, apply jet lemma. G=0 => rational F=0 => all principal parts0 => all input coefficients0. If h≤0 this immediate. Hence rank M L d.
 
**Row-domain onto sign.** If n m≤M L d, need zero annihilator. Covectors x_i∈B* annihilating actual evaluated spans iff for every α and j=1..d, Σ_i (t_i−uα)^(-j) x_i annihilates Lα. Form rational function (H(t)=Σ_i x_i/(t−t_i)in B^*(t)). Derivatives of order0..d−1 at uα give these sums up to nonzero scalar/sign, since disjoint nodes. Hence order-d jet of H at uα in true subspace Lα^⊥⊂B*, dim c. Multiplying Q(t)=prod(t−t_i) (nonzero at poles uα) gives numerator vector G degree<n, jets in same Lα^⊥. Apply same jet no-kernel lemma with ambient B*, subspace dim L'=c, complementary codim L, and h=n≤M L d/m. Condition M (c/m)(1−c/m)>1 symmetric. Generic annihilator subspaces correspond to generic L. Thus G=0, H=0, all distinct-pole residues x_i=0. Rank nm. Both signs includes equality. 
All finite linear matrices polynomial in actual a_iα,Z,L choices, denominators fixed nonzero; displayed witness gives generic max rank for arbitrary generic such scalar parameters and subspaces. No rank-one torus transport assumption. 
 
## 4. Physical AOP marker relevance and honest missing integration
 
For physical Y many dimensions, generic fixed M multilinear core covectors gα, actual pure common zero sections for subsets (≤M fixed, D→∞) reduced irreducible and span exact kernels by our proven complete-intersection/Koszul lemma. Let marker B space m and F0=⊕ gα⊗Lα (actual covectors). True pure points in F0^⊥ span it: if K0=∩ker gα, common-section pure span K0 gives K0⊗B; section of all except α spans K0⊕eα for any splitting Y=K0⊕span dual eα to gα, tensor with Lα^⊥ gives eα⊗Lα^⊥; these sum exact annihilator. No fake radials. Actual core eval map [gα]:Y Segre→P^{M-1} dominant for generic forms when D≫M (generic linear projection incidence, or local differential full rank at one smooth pure point by freely chosen covectors). Thus actual owner core products can realize generic scalars a_iα and actual last vectors z_i, with true core-rank opens, and marker B-arm quotient matrix is exactly above.
 
But common F0 supported marker and all tested own B factors in reserve gives separate reserve tangent source/coker. With marker dims m=b−R, projection q0=k m+s_m, reserve S_r=R+D−1, low total s=s_m+s_r, high κ=S−s. To balance both independent blocks at true adjacent rank needs s_m/m≈s_r/S_r≈s/S with rounding exact; generally not integer, and reserve→marker physical velocity of a high relation supported only in reserve reads zero on F0. Thus this theorem alone **does not close W≪period AOP**. Need genuine reserve coupling/base B motion or exact block arithmetic with joint true row transfer, not claim from marker rank. We are investigating. It is nonetheless full generic marker rank theorem independent of period, and may consume other mixed tangent sources after precise geometry. 
 
Prototype diagnostic before proof: fixed primes GF1009 small dimensions confirmed full with M≥2k+2, k2/3, m4,5,7, s1 or floor(m/2), n=k m+s,d=m; M=k+1 always deficit s(m−s) (common intersection), M=k+2 mostly full but k2,m7,s3 with unequal L dims [5,4,4,4] deficit1 in one chosen run. Exact theorem explicitly equal L and M x(1−x)>1, no inference from diagnostic unequal sizes. No exhaustive numeric sweep or Lean.
