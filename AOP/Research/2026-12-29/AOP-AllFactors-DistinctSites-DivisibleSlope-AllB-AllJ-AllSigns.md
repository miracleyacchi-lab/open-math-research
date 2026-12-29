# Divisible-slope distinct-site theorem: arbitrary c=bj+1, offset j, all signs

Status: proposed full theorem, independent audit requested. Extends the dense b=1 and half-slope b=2 distinct-site proofs to arbitrary b≥3 when c−1 is a multiple of j. The central new ingredient is a uniform scalar rank-spectrum bound for arbitrary diagonalizable sectional transforms, with loss charged to the true eigenvalue-coefficient parameter degeneracies. Off-divisible slopes and smaller-size formats are not claimed.

## 1. Setup and actual grouped distinct-site data

Let c=bj+1,b≥3,j≥2, chosen axis vector dimension c and offset j. Other Segre chart size L, ambient M, largest block h. Use t grouped generic old marks per axis slice and γ common pure fibers, q=M−γ−t(L+c)−j≥0, r=q+j. Assume L≥10^6 c⁴, h≤L/(100c²), M≥(L+c)^6,t≥j e3, at least 7 ceil(log2 j) nontrivial other factors. These are explicit broad many-factor sufficient gates. Initially take near-perfect lower room 0≤R=cq−jL≤c², and put k=L−br. Then k≥L/(2c),h≪k, r≤L/2, and
r=jk+bj²+j+R,   k=(L−bR)/c−bj.
Use j distinct old anchors u_i in the common quadratic slice0, with each actual extra axis vector e0 plus its own disjoint group of b linear basis axes. The exact direct-sum E3 fixed osculation + moving actual span-map proof of DistinctSites-ExactLeading gives genuinely jointly general r-row tuples Q_i,C_i for all j anchors, independent quadratic source tuples and arbitrary correlated other jets. All individual true first-linear jets B_{ia}^{(l)} (a=1..b, l each anchor) surj. Combined own group B_i=(B_{ia}^{(i)}) onto C^{br} by the accepted arbitrary-axis one-extra theorem on those b slices (effective q'=r, br≤L). Each subset's actual rank min(L,|I|r) is obtained the same way with the omitted pure mark. Choose any combined right inverse pieces s_{ia}, K_i=ker B_i dim k, P_{ia}=s_{ia}B_{ia}^{(i)} mutually disjoint sectional images dimension r. Their other-site maps A_{ia,l}=s_{ia}B_{ia}^{(l)} rank r. These constructions are actual; no generic correlation assumed between them and Q_i.

For generic distinct-site velocities each linear slice's j normalized added value lines B_{ia}^{(l)}v_l are independent by surjectivity and separate v_l variations. The actual direction domain preserving those lines in group i has basis K_i and the b projected vectors for each l. For its own l=i, use v_i plus P_{ia}v_i,a<b (since their sum recovers omitted slot modulo K_i). Thus the genuine first quadratic output leading columns are
H_{Q_i}(v_i)K_i;
Q_i(v_i), H_{Q_i}(v_i)P_{ia}v_i (a<b);
H_{Q_i}(v_i)A_{ia,l} v_l (a≤b,l≠i).
Their total dimension if independent is jk+bj²=r−j−R. We will prove this full list independent, eliminating every skew or directed cross kernel; only own j radial lines remain after quotient by the true Q_i(v_i) axis values.

## 2. Scalar rank-spectrum notation for an arbitrary sectional transform

At fixed i, an own quadratic relation uses A=f Id+Σ_{a<b}g_a P_{ia}, not identically zero. Because the P's are sectional projections with disjoint ranges and residual K_i, A is diagonalizable: b original slots of sizes r,...,r,r+k (last includes K_i), with respective eigenvalues f+g_a and f on last. After merging equal eigenvalues, let the dimensions of distinct eigenspaces be n_ν (sum L). Let normalized z=n_0/L if zero eigenvalue exists, else 0. Write n=1−z and
Popp=Σ_{unordered nonzero opposite pairs ν,-ν}(n_ν/L)(n_-ν/L).
Then Popp≤(1−z)²/4. For the full symmetric scalar Hessian space the transform T_A(H)=HA+AᵀH has kernel/lost coordinate dimension
F_lost=n_0(n_0+1)/2 + L² Popp
(with absent zero class term 0). Its image loses only the zero-zero block and opposite-eigenvalue cross blocks; every other entry is multiplied by a nonzero scalar in an eigenbasis. The eigenspace decomposition parameter dimension D=L²−Σ n_ν²≤L²(1−z²−2Popp), and also if z>0, D≤L²(2nz+n²). These are dimensions of ordered complementary subspaces (GL_L / product GL_{n_ν}); hence valid over arbitrary projections/sectional eigenspaces. Varying the projective eigenvalue ratios costs ≤b parameters. For each finite pattern (which original slots merge, which class is zero, which distinct nonzero classes opposite), let
t_deg=b−#distinct classes + (0 or1 zero flag) + #opposite pairs.
Its projective ratio parameter dimension is exactly ≤b−1−t_deg: equality-merging, independent zero setting, and disjoint opposite-pair equalities are independent; all-zero A excluded. A regular transform, with no zero or opposite classes, has no lost coordinates. An exceptional transform has t_deg≥1.

The allowed mixed Hessians are a linear subspace of full symmetric space of codim F_mix=Σ n_orig(n_orig+1)/2≤L²/(200c²)+L/2. For any rank threshold s, normalized σ=s/L, the codim of rank≤s for T_A(H) on mixed H is at least either of:
- full-image bound: L²( (1−σ)²/2 − z²/2 −Popp ) − zL/2 − F_mix.
This is full symmetric rank variety codim ≥(L−s)²/2 minus lost map dimension, then subtract mixed codim on restricting H.
- cross bound when z>0: L²(n−σ/2)(z−σ/2)−F_mix, provided factors nonnegative. Indeed zero diagonal block of transformed matrix forces rank≥twice rank of its active/zero cross matrix (invertible cross p-minor gives invertible principal 2p block with one diagonal block zero). The transform maps all full H cross entries arbitrarily to this cross rectangle, so rank≤s costs at least (nL−s/2)(zL−s/2).
All estimates uniform in arbitrary eigenbases and actual correlations (mixed subspace codim independent of basis).

## 3. Uniform λ-rank spans and the allowable low-rank loss

Let p=u−1≤j−1 be preceding-site count. For the quadratic relation we may enlarge its constant F span to ANY plane of dimension F_max=(j−1)k+b(j−1)². The resulting row quotient dim
m=r−F_max=k+b(2j−1)+j+R
satisfies m=L/c+O(c²), specifically m≤L/c+c+j+R. For thresholds s0=m+500c,s1=2m we have s0/L≤1/c+1/(1000c²), s1/L≤2/c+2/(1000c²), from L≥10^6 c⁴ and R≤c² (since c≥7). 

For generic Q of r rows, if there are N linearly independent scalar coefficient vectors λ_l all giving transformed Hessian rank≤s, then at fixed λ_l their mixed Hessian combinations are arbitrary independent mixed coefficient matrices. Thus these constraints cost at least N times the above appropriate codim in Q coefficient space. Vary arbitrary eigen-decomposition (D parameters), eigenvalue ratios (≤b), and λ_l (≤Nr). If N*codim>D+b+Nr, the bad image is proper, hence uniformly every such A has low-rank λ locus with span dimension<N. These are finite constructible patterns/rank incidences. We now check the exact bounds.

### Low threshold s0

Write σ=s0/L. For regular type z=Popp=0, N=3 works: since c≥7, σ≤.143, normalized codim margin against D≤L² is ≥(3/2)*.857²−1−3F_mix/L²>.10. So low-rank λ span≤2, which is ≤j+t_deg.

For exceptional type c≥9, we prove N=4 works in every case (hence low span≤3≤j+t_deg). If z≤1/2, use full-image and D≤1−z²−2Popp:
(4*codim−D)/L² ≥2(1−σ)²−1−z²−2Popp−2z/L−4F_mix/L².
Here z²+2Popp≤z²+(1−z)²/2≤1/2 on [0,1/2], and σ≤.112 for c≥9. Thus margin ≥2*.888²−1.5−2/L−4F_mix/L²>.077−small> .07.

If z≥1/2, use cross bound and D≤2nz+n². Since n≥r/L≥j/c≥2/c, n≤1/2, we get
(4*codim−D)/L² ≥ n(2−3n)−2σ+σ²−4F_mix/L².
The concave quadratic on n∈[2/c,1/2] has minimum at endpoints. First endpoint after the σ terms is at least 2/c−11/c²−2/(1000c²)>.77/c; second ≥.25−2/c−2/(1000c²)>.027 at c≥9. Subtracting 4F_mix/L²≤.02/c²+2/L still yields margin >.02/c. Both cross factors positive. These margins exceed (b+4r)/L² under L≥10^6 c⁴. Thus strict incidence gate holds in all these exceptional patterns.

The only remaining c=7 is j=2,b=3. Its original eigen slots sizes normalized r/L≈2/7 and (r+k)/L≈3/7 (within .001 of these), each ≥.285 and at most .43. If no merges, any exceptional type has z≤.43, Popp≤.123 (at most one opposite pair). For z≤1/2, N=4 normalized margin ≥2*.857²−1−.43²−2*.123−small>.037. No nonmerged zero case has z≥1/2. If exceptional type has a merge, t_deg≥2; allow N=5 and span≤4≤j+t_deg. For z≤1/2, the same full-image comparison yields
(5*codim−D)/L² ≥(5/2)(1−σ)²−1−1.5 z²−3Popp−small
≥2.5*.857²−1−.75−small>.086
because 1.5z²+.75(1−z)²≤.75 on this interval. For z≥1/2, cross comparison gives n(3−4n)−(5/2)σ+(5/4)σ²−small; n∈[.285,.5], concave n(3−4n)≥.5, so margin >.5−.3575−small>.14. Again strict. Thus in ALL patterns, the span of low-rank λ at s0 has dimension at most j+t_deg (regular actually ≤2; exceptional ≤3 except this allowed4).

### Intermediate threshold s1

Use N=400c (overgenerous). Since σ=s1/L≤.286, if z≤1/2, z²/2+Popp≤z²/2+(1−z)²/4≤.25 and full-image codim normalized≥.5*.714²−.25−z/(2L)−F_mix/L²>.004. If z≥1/2, n≥j/c≥2/c and σ/2≤1/c+1/(1000c²), so cross normalized ≥(.999/c)*(.356)−F_mix/L²>.34/c. In both cases N times codim exceeds D+b+Nr with L enormous (D≤L²,Nr/L²≤400c/L). Hence intermediate low λ span dimension≤400c−1, projective dim≤400c−2 uniformly over all A.

## 4. Uniform affine fiber bound, charged to actual parameter degeneracies

In ANY constant output quotient of dimension m, take its coefficient annihilator F^⊥ of dimension m. Remove the intersection with the low-rank span at s0 by taking a complementary row space, discarding ℓ≤j+t_deg rows (regular ℓ≤2). For every nonzero λ in this complement, transformed scalar Hessian rank>s0=m+500c. Those whose rank≤s1=2m have projective stratum dimension≤400c−2; those above s1 have trivial projective dim≤m−1. For arbitrary affine-linear shifts of the vector quadratic P_Q(w,A w) (and componentwise constants) the Jacobian-deficiency condition for these m−ℓ rows means some projective λ in this complement has scalar gradient zero. Its affine-linear gradient equations have solution dim≤L−rank(T_A(Hλ)). Thus the rank-deficiency incidence dimension is <L−m (both strata: low/intermediate gains ≥100c, high gains≥2). Every affine fiber then has dimension≤L−(m−ℓ) by the same smooth-point differential argument as previous c5 proof: a component larger would lie in the strictly smaller rank-failure locus. This is an exact every-fiber bound
codim fiber ≥ m−ℓ,      ℓ≤j+t_deg,
uniform over arbitrary constant quotient, sectional A and affine shifts, not generic independence of actual projections.

## 5. Fixed-previous distinct-site directed leading induction

Suppose p=u−1 preceding sites' columns independent (p=0 start), F_dim=p k+b p² constant. Moving w=v_u has:
- k+bp linear columns H_{Q_u}(w)Y, Y=K_u+span(A_{ua,l}v_l:a≤b,l<u), independent lift basis by disjoint sections and actual value families;
- bp incoming linear maps H_{Q_l}(v_l)A_{la,u}w;
- b quadratic columns Q_u(w),H_{Q_u}(w)P_{ua}w(a<b).
A relation is H_Q(w)y + incoming sum + P_Q(w,A w) ∈ F, with arbitrary assigned coefficients in these actual column spaces (and A=0 if all quadratic coefficients vanish).

For nonzero quadratic coefficient normalize projective ratio. Enlarge F if desired to arbitrary F_max giving m in §3. In a fixed eigenvalue pattern parameter dimension ≤k+2bp+b−1−t_deg (linear y,incoming coefficients,eigenvalue ratio). Fiber bound of §4 then gives union bad codim ≥m−ℓ−(k+2bp+b−1−t_deg) ≥ j+R+1+t_deg−ℓ ≥ R+1. Thus this relation type is excluded generically even if codim only one.

For all quadratic coefficients zero, use the exact shifted-lower-rank method of HalfSlope-AllJ-AllSigns and DistinctSites-ExactLeading. Uniform H_{Q_u}(x) rank≥r−1 for nonzero x (r≤L/2,h tiny, support determinant incidence). If all incoming coefficients zero, use projectivized y, giving positive codim. Otherwise normalize one incoming coeff in a site l. Its combined cross A=Σ_a e_{la}A_{la,u} has rank≥r (images disjoint, at least one surj component). The uniform PairSpanGate extends to rank≥r by restricting im A to any r-plane (as in half-slope proof); now take ρ=F_dim+bp+3 and d=r−ρ≥k. Indeed at p=j−1, d=k+bj+j+R−3≥k. Use test count a0=32c² and the same inequality d[a0(r−h−ρ)−binom(a0,2)]>2L²+2a0L since k≥L/(2c), h tiny, L enormous. Here r−h−ρ=d−h≥L/(3c). Union over normalized incoming coefficient family ≤bp−1 remains proper in preceding v_l because a0+bp−2<L. Thus generic preceding velocities guarantee raw shifted rank>ρ uniformly all y,incoming nonzero choices, by independent Q_u,Q_l shifted span lemma. For fixed incoming coeffs, rank≤r−2 locus in y finite by affine infinity and the uniform homogeneous polar bound. Its bad relation incidence codim≥(bp+4)−(bp−1)=5. The nonexception relation params k+2bp−1 and rank≥r−1−F_dim give bad codim≥r−F_dim−k−2bp≥b+j+R. All algebraic linear relation cases excluded generically.

Induction proves the true full jk+bj² directed column list independent. The j actual group linear constraints filled by their combined onto B_i, after preserving all j value lines, leave precisely the above space. Quotient quadratic image by the j actual Q_i(v_i) lines, which correspond exactly to own radial directions. Thus its kernel consists of precisely those j own radials, no skew. This is full exact leading in the abstract coefficient sense and in the actual chart normalization, not a rank estimate from independent arbitrary assignments.

## 6. All genuine radials via three varying actual conormal tuples

Own corrected radial at distinct site i:
R_i(v_i)=C_i(v_i)−H_{Q_i}(v_i)Σ_{a=1}^b s_{ia}H_{ia}^{(i)}(v_i).
This is the actual radial normalized column after canceling the b active slice derivatives by the genuine combined right inverse. The leading list includes every own polar K_i, so the independently auditable ThreeConormal-Perfect proof applies without change: generic scalar corank gap >3 against K_l follows from rank-a=2c mixed Gram stratum and h≤L/(100c²), k≥L/(2c) (corank max≤L/(2c)+c; with k=(L−bR)/c−bj≥L/c−O(c²), strict). At fixed moving w the annihilator span over generic preceding tuples must have dimension≥3, else projective λ dimension≤1 and own H_{Q_l}(v_l)K_l annihilation rank≥3 would not cover generic v_l. Select three preceding tuples, H3 independent w eval on their simultaneous rank-good open; generic putative radial failure costs≥3H3 constraints in genuinely general C_i. Arbitrary correlated aux count ≤b j² rL + b r H2dim +3(j−1)L+3 a r ≤j²L²+(1/2−1/(4c))L³+6jL because b r=L−k. This is strictly below 3H3dim≥(1/2−3/(200c²))L³. Induct all j actual radial increments, no remaining skew, full genuine lower rank at actual small nonzero ε.

## 7. All upper/deeper lower signs by exact-square unequal-row augmentation and row reduction

Given original upper q≤q_B=floor(jL/c), set r_B=q_B+j,k=L−b r_B,δ=jL−c q_B≤c−1, r_Q=j k+bj²+j=r_B+δ. Sum r_Q+bj r_B=jL+cj equals number of extended chart/axis derivative columns. In this unequal-row algebraic problem all preceding proofs apply with Q_i,C_i row count r_Q and each B row count r_B: r_Q=jk+bj²+j gives effective R=0, r_B/r_Q differ≤c−1, r_Q≤L/2 (b≥3 large margin), k≥L/c−bj, m=k+b(2j−1)+j etc. In §2/3 the projection eigenspace sizes are r_B,...,r_B,r_B+k, each≥jL/c (since q_B+j≥jL/c), same z bounds; c7 size estimates still hold. λ count≤N r_Q, all prior inequalities retain strict margins. §5 shifted PairSpanGate uses im A size≥r_B; r_B−h−ρ≥d−δ−h≥L/(3c), same. Uniform polar rank r_Q−1 valid. §6 unknown H cost b r_B H2, prior radial constants r_Q, same strict count; scalar corank uses r_Q≤L. Thus the exact-square augmented normalized matrix is full row rank.

Actual original multi-site Q_i,C_i joint generic tuples extend generically to r_Q rows; each actual B_i^{(l)} extends to r_B rows, and combined own group becomes onto br_B≤L by generic extensions (original upper group onto, all added rows free). These are only algebraic extension coefficients. Each distinct actual evaluation function germ stacks additional polynomial rows with the prescribed vanishing orders/jets; all original analytic Taylor terms exactly preserved. On disjoint neighborhoods of distinct anchors evaluate the same genuine actual chart paths and their derivative/value columns. The full-rank exact-square limit determinant proof applies to these extended germs and hence at actual nonzero ε. Linear row projection onto the original derivative/value rows is exact for all ε because no original function or derivative was changed. Thus full extended rank gives original upper fill.

For original critical lower with row size r_original≥r_Q, reverse the projection. Choose a general r_Q-row subplane of the actual own annihilator, giving still generic joint distinct-anchor Q_i,C_i by restriction. In each active linear slice choose a generic r_B-row subplane. At an own group site the original b full linear jet subspaces have exact sum rank min(L,|I|r_original) for every subset I, by the actual smaller-axis one-extra theorem. Since |I|r_B≤L and r_original≥r_B, every subset has sum dimension ≥|I|r_B. The linear Hall/Rado theorem (choose r_B copies per slot; the generic independent choice condition follows from existence of independent representatives) yields generic subplanes giving full combined br_B rank. Individual surjections at other sites retained automatically. These row choices depend only on actual first jets and true generic opens; no assumed independence of resulting B from Q. The row-reduced exact-square analytic matrix has full rank jL+cj (same proof), hence original matrix full column rank. This covers every deeper critical lower q≥q_B+δ. Those 0≤R with q−q_B<δ have R<c², already covered in §§1–6. All original critical r_original≤L with these dimensions. Thus all signs are accounted for without any same-sign block splitting or unbounded finite enumeration.

This proves the divisible primitive slope family c=bj+1 with arbitrary b,j≥2 under explicit broad many-factor conditions, subject to audits. It does NOT prove c−1 indivisible by j, arbitrary factor-size regime, or general AOP.