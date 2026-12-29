# Odd axis c=5 small room: uniform quadratic relation fibers and exact two radial repairs

Status: proposed proof, independent audit requested. Under broad many-factor gates, this completes the fixed-velocity rank-drop codimension and both true radial repairs for c=5, R≥2. It reduces the final skew to the stated critical-root problem, proved separately only if the accompanying critical-divisor/selection note verifies. No claim R=0,1 or arbitrary c≥7 yet.

## 1. Setup

Use the genuine two-extra disjoint-group star with c=5 (b=2), q=M−γ−t(L+5)−2, r=q+2, k=L−2r, R=5q−2L, so r=2k+R+10. Assume 2≤R≤6, L≥100000, h≤L/30, the previous large many-factor/osculation gates (M≥(L+5)^5,t≥e3), and genuine rank of the first jets and Q,C. All prior accepted leading gates hold (c5 leading covers R≥0). Use true sectional projections P1,P2 onto the first r-dimensional summand in each group, alongside K1,K2. They may correlate arbitrarily with Q,C.

The numerical bounds used below include .4L≤r≤.401L, k≈.2L, and for α=0,1 the output quotient dimension m=r−k−2−α=k+R+8−α lies between L/5 and .201L. More precisely m≤L/5+8; hence m+16≤.201L and 2m≤.401L under L≥100000. The forbidden symmetric-matrix dimension is F=Σ_i n_i(n_i+1)/2 ≤ hL/2+L/2 ≤.017L².

## 2. Uniform scalar rank spectra after any two-eigenvalue symmetric transform

Let A=(f/2)Id+gP where P is ANY rank-r projection, and (f,g)≠(0,0). For a mixed symmetric Hessian H, put H_A=HA+A^TH. There are three types:
- regular: both eigenvalues of A and their sum nonzero. The transform on the full symmetric matrix space in the eigenspace decomposition is an invertible blockwise scalar map. Its rank≤s condition therefore has codim (L−s)(L−s+1)/2, and inside the mixed Hessian subspace codim≥(L−s)²/2−F.
- opposite nonzero eigenvalues: cross block becomes zero, the two diagonal blocks remain arbitrary scalar transforms. For rank≤s, their coranks have total≥L−s, so the codim in full matrices is ≥(L−s)²/4. Thus inside the mixed subspace codim≥(L−s)²/4−F.
- one zero eigenvalue: cross block nonzero scalar transform and one diagonal block zero. Such a block symmetric matrix has rank at least twice the rank of its cross block: if cross rank p, choose invertible p×p cross submatrix, and its paired 2p×2p principal matrix with one diagonal block zero is invertible. Consequently rank≤s forces cross rank≤floor(s/2), and its codim in full matrices is ≥(r−s/2)(L−r−s/2). Inside mixed subspace subtract F.
All statements are invariant under the arbitrary coordinate change to the two eigenspaces; subtracting the fixed codim F of the mixed subspace is always valid for dimension upper bounds on intersections. The latter two types correspond to just three finite projective ratios [f:g], rather than an extra parameter. Scalar nonzero A is regular.

For a general r-tuple Q of mixed Hessian rows and any such P,[f:g], let D_s be the coefficient λ locus where transformed scalar Hessian (H_λ)_A has rank≤s. If its span has dimension≥u, choose u independent coefficient vectors λ_j. For fixed independent λ_j, their Hessian linear combinations are jointly arbitrary independent mixed matrices as Q varies. The rank constraints cost at least u times the above type codim in Q parameters. Vary P (rank-r projections are decompositions of dimensions r,L−r, parameter dim 2r(L−r)≤L²/2), projective ratio (≤1), and u λ vectors (≤ur). Thus whenever u times the type lower bound exceeds L²/2+1+ur, generic Q avoids such u independent λ, **uniformly over all P and ratios**. This is a finite constructible incidence for the thresholds chosen below, hence simultaneous open generic Q, irrespective of actual P correlation.

Take s0=m+16 and s1=2m (for both α choices). For s0≤.201L, regular codim≥(.799²/2−.017)L²>.30L², opposite ≥(.799²/4−.017)L²>.142L², zero ≥(.4−.1005)(.599−.1005)L²−.017L²>.132L². Thus u=2 regular, u=4 each exceptional type meet the strict gate at L≥100000. The spans of all λ rank≤s0 have dimension at most 1 regular, 3 exceptional. For s1≤.401L, regular codim>(.599²/2−.017)L²>.162L² (u=4), opposite >.072L² (u=8), and zero >.062L² (u=10). Hence the spans of all λ rank≤s1 have dimension at most 9 in every type. Strict arithmetic uses ur≤10*.401L and 1, much smaller than the positive L² margins; all decimal constants are terminating rationals. Include both α=0,1 thresholds simultaneously by finite intersection.

## 3. Uniform affine fiber bound with loss at most one or three

Let F_c⊂C^r be ANY fixed f_c=k+2+α-dimensional constant quotient kernel, m=r−f_c. Consider any polynomial map G:V→C^r/F_c whose quadratic part is P_Q(w,A w), and arbitrary linear and constant parts (they may correlate arbitrarily with all coefficients). Its scalar Hessian in λ∈F_c^⊥ is (H_λ)_A up to irrelevant nonzero scalar normalization. Intersect the span of the low-rank λ's from §2 with F_c^⊥, and choose a complementary row subspace of dimension m−ℓ, with ℓ≤1 in regular type, ≤3 exceptional. Restrict G to those rows. Every nonzero λ in this complement has transformed Hessian rank>s0=m+16. If rank≤s1=2m, its projective λ stratum has dimension≤8 by the uniform span bound 9. If rank>2m, use the trivial projective λ dimension≤m−1.

Jacobian rank failure for these m−ℓ rows implies existence of such a projective λ with the gradient of its scalar polynomial zero. For fixed λ the gradient equations are affine-linear on w, of solution dimension≤L−rank(H_λ)_A, constants not affecting the bound. Thus the rank-failure locus has dimension at most max(L−(m+17)+8, L−(2m+1)+(m−1))≤L−m−2. Every affine fiber of the subsystem has dimension≤L−(m−ℓ): if an irreducible fiber component were larger, all its smooth points would have deficient differential rank (full rank gives local expected dimension by implicit function theorem), but that rank-failure locus has smaller dimension. Therefore every full G fiber also obeys
dim fiber≤L−m+ℓ,  ℓ≤1 regular, ℓ≤3 exceptional.      (Fiber)
This is an upper bound on every affine fiber and arbitrary shifts/output quotients, not just a generic fiber.

## 4. Fixed-v rank-drop codim≥3 for true leading columns with arbitrary augmented constant

For fixed v with actual leading constant space F_v=H_Q(v)K1+span(Q(v),H_Q(v)P1v) dimension k+2, moving input space Y=K2+span(v,P2v) dimension k+2, let optionally augment F_v by ANY one constant Z outside it (α=1). The remaining moving columns of the genuine E in the quotient by that constant space are k+3 linear, two quadratic:
H_Q(w)Y, H_Q(v)P1w; Q(w), H_Q(w)P2w.
A nontrivial relation is exactly
H_Q(w)y+e H_Q(v)P1w + f Q(w)+g H_Q(w)P2w ∈ F_c
(y∈Y, F_c=F_v or F_v+CZ).
If f=g=0, the independently proposed MixedPolar-UniformLowRankSpans-LinearRelations proof bounds the bad incidence codim≥4, for generic v, and indeed for every fixed v outside its explicit finite low-rank-span sums with F_v,Y ranks good. Its explicit size gate L≥100c³ holds here. (No quadratic relation was inferred there.)

If (f,g)≠(0,0), normalize one coefficient to 1. The quadratic part is P_Q(w,A w) for A=(f/2)Id+gP2. The actual other terms are affine-linear in w. In regular type relation parameters have dimension ≤(k+2)+1+1=k+4 (y,e,ratio). By Fiber their union bad codim is ≥m−1−(k+4)=R+3−α. In exceptional type ratio is one of finitely many, parameters ≤k+3, fiber loss≤3, so codim≥m−3−(k+3)=R+2−α. Both are≥3 when R≥2, α≤1. Thus the total actual rank-drop locus of this fixed-v E quotient matrix has codim≥3. The same is true for interchanging the two actual groups. This uniform statement uses only actual F_v,Y rank and the explicit low-rank-span avoidance of the fixed v, not an assumption of generic independent projectors or extra Z.

## 5. Reflexive cubic saturation and both actual radial repairs

For each generic v and α=0,1, the columns above are independent and their rank-drop codim≥3 as just proved. The graded polynomial quotient has the length-one free resolution with k+3 degree-one and two degree-two independent columns. It is torsion-free and S2, hence reflexive, by the depth/localization argument of the independently audited RoomOne-Reflexive-Module proof (exact same proof for two quadratic columns). A corrected true moving radial
R2(w)=C(w)−H_Q(w)S2(w),    S2(w)=Σ_{a=1}² s_{2a}H_{2a}(w)
is a cubic vector. If its class vanishes identically or along a divisor on the column rank-good open, the homogeneous reflexive height-one intersection gives a global polynomial representation
R2_proj = f_d V_{3−d} + Σ_{k+3 linear} A_i P_i + Σ_{2 quadratic} B_i a_i,
with d=1,2,3, nonzero homogeneous divisor f_d (arbitrary linear if class identically zero), homogeneous polynomial vector V of degree 3−d, full quadratics P_i and full linear forms a_i. This is exactly the earlier reflexive argument: divide class by f in all height-one localizations; global quotient homogeneous, nonnegative degree; lift and multiply, using graded exactness. The rank minors are homogeneous, so codim1 components indeed have homogeneous irreducible primitive polynomials.

For fixed good aux data and Q, C projected to this constant m-dimensional quotient is an arbitrary m-tuple of mixed cubics. The correction term is fixed even if its actual coefficients correlate with C; we uniformly vary all aux. Let b_d=binom(L+d−1,d), b0=1. Bad polynomial representations have dimension ≤max_{d=1,2,3}(b_d+m b_{3−d})+(k+3)b2+2L. The auxiliary dimension may be bounded as in SevenRoom by 2br(L+H2dim)=4r(L+H2dim)≤L³+2L², plus v and Z cost ≤L+r, with rational pivot charts for the actual right inverses. Thus the bad C image is proper if
m H3dim > L³+2L²+L+r + max_d(b_d+m b_{3−d})+(k+3)b2+2L.
It holds broadly here: m≥L/5,H3dim≥(1−3h/L)L³/6≥.15L³, so LHS≥.03L⁴. For L≥100000 the RHS is ≤5L³+5L²+4L using m,k≤L,b2≤L²,b3≤L³; strict. This uniform incidence works for α=0,1 and both group roles. Hence for genuinely generic actual Q,C all good correlated auxiliary choices have no such moving radial divisors, and no identically vanishing class.

With α=0 both radial classes are generically nonzero modulo E separately. In particular R1(v) is generically outside F_v. Now fix such generic v and take α=1 with Z=R1(v), permitted arbitrary and correlated. The moving R2 generically augments E+R1, with failure locus codim≥2 on their rank-good open. Since E+constant quotient bad locus has codim≥3 from §4, the full moving column list (linear, quadratic, and the actual cubic R2) is independent and has rank-drop codim≥2.

This proves both actual radial repairs simultaneously at generic pairs, under R≥2, not merely separate marginal rank. The true normalization formulas are precisely those in the already audited nonscalar AllRepairs note.

## 6. Exact remaining critical-root obligation for the final genuine skew

Assume generic skew failure. As before, its oriented (2,1) part J_v(w)=dC_v(w)−P_Q(v,S1_polar(v,w))−P_Q(w,S2(v)) must belong to E+R1+R2 generically (scale w independently). Fix generic v. By §5 moving columns are independent with bad rank locus codim≥2. UFD Cramer saturation forces polynomial coefficients for J_v modulo the fixed F_v+C R1(v). Since J_v is homogeneous linear in w, only constant coefficients of linear columns can occur. Thus for generic v,
J_v(w) ∈ F_v+C R1(v)+ H_Q(w)Y + C H_Q(v)P1w  for all w,
where the last two terms mean a fixed linear-map combination in w.

This containment specializes at any actual v with F_v,Y rank good, avoiding the finite low-rank-span sums from the linear-relation lemma, and R1(v)∉F_v: §4 with α=1 then guarantees the needed same maximal rank of the fixed linear-map column space, since evaluating at some good moving w makes those linear columns independent. Rank-constant containment is closed in the corresponding chart. If we can find such a v and λ with H_λ corank exactly two, v∈ker H_λ, and C_λ restricted to that kernel line having a simple zero at v, then choose w0 in ker H_λ with dC_λ,v(w0)≠0. Pairing the specialized identity with λ at w0 kills F_v, R1(v) (because C_λ(v)=0), all linear maps H_Q(w0)Y,H_Q(v)P1w0 and the two correction terms in J. It forces the nonzero cubic derivative to vanish, contradiction.

This final existence problem is genuine, because the small-r critical variety need not avoid our arbitrary correlated F_v rank failures by the old ternary ambient dimension argument. The separate CriticalDivisor note must address it via the actual bilinear critical incidence and low-degree nonvanishing/root selection. Until independently verified, the result here is precisely two real radials repaired plus saturation reducing the final rotation to that critical root.