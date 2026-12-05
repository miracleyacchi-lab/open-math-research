# Global conormal rank-profile exclusion and coupled determinantal incidence

2026-12-05 JST. Target: `Arxiv.0805.3777.isGenericRank_of_le_critical`. Status M: mathematical necessary conditions, including an all-critical-format strict lower bound for the smallest-axis multilinear rank; C: completed exact arithmetic and finite-field consistency tests; P: not formally verified in Lean; O: original conjecture open. User explicitly requested a move away from constructing isolated infinite families toward all-dimensional proof. No new infinite family or overall coverage claim is made here.

Starting ledger blob `c05d9486f99a9d8a48e2066926f4cafa252cc4e6`, fixed source `de4c0efe6f5b15b0994c9d4acdd21c450c700c8e`. Read latest ledger, in particular F042, F043, F044, F045, earlier plateau and all-dimensional obstruction entries, and recent unequal-transfer/bridge-forest and parallel packet results. Three attempted archived proof paths for F043–F045 returned 404; only their ledger records were read in this session, not the underlying original files. The present proofs independently establish their needed elementary pair-normal bounds. Read RESEARCH_WORKFLOW and VERIFICATION. Checked the original Friedland abstract, current formal statement and Left to Solve status, and Abo–Ottaviani–Peterson's secant induction abstract. No exhaustive historical re-audit or claim of priority.

## 1. Universal model and pair-rank loci

Let n=(n1,n2,n3) be any positive dimensions, r>=max n_i, over C. For r generic triples of factor vectors (x_l^(1),x_l^(2),x_l^(3)), let K be the annihilator of the sum of their full rank-one tangent spaces. Equivalently H in K is a trilinear form such that for every label l and every choice of the free variable, H(x_l^(1),x_l^(2),-)=H(x_l^(1),-,x_l^(3))=H(-,x_l^(2),x_l^(3))=0. The generic r-term differential is surjective iff K=0. At expected r, dimension count and dominance then give the desired generic rank. For the original sorted critical range r>=c+1, so the premise r>=max n holds. The known exceptional (3,odd,odd square) formats are excluded from the conjecture but not from the necessary conditions proved below.

For each pair of axes j,k let V_jk be the vector space of bilinear forms vanishing on ALL r corresponding marked pairs. For 1<=t<=min(n_j,n_k), put

    D_jk(t)=t(n_j+n_k-t)-r.

For generic pairs, the affine cone of rank<=t forms in V_jk has dimension at most [D_jk(t)]_+, and if D_jk(t)<=0 it contains no nonzero matrix. Proof: the projective determinantal variety of rank<=t has dimension t(n_j+n_k-t)-1 (rank factorization). At any fixed nonzero matrix, its bilinear polynomial is nonzero, and the equation of vanishing on a pair is a hypersurface, codimension one in the pair space. The incidence with r independent pairs has dimension at most dim(pair parameter space)+t(n_j+n_k-t)-1-r. The generic fiber bound gives the assertion. This is uniform over all matrices and holds simultaneously for the finitely many t, not merely for a fixed chosen matrix or finite-field sample.

For a fixed mark l the additional conditions M(x_l^(j),-)=M(-,x_l^(k))=0 restrict M to a bilinear form in dimensions n_j-1,n_k-1. The other r-1 pairs project to generic pairs on these quotients. Applying the same incidence proof shows that a nonzero rank-t matrix satisfying the marked normal conditions must obey

    t(n_j+n_k-2-t)>=r,   t<=min(n_j-1,n_k-1).                 (1)

This is a necessary bound at the actual marks, not just an abstract matrix-space assertion. The generic opens for all pair choices and labels have a nonempty intersection. Each of the three factor lists can in addition be taken full spark: every n_i distinct vectors independent.

## 2. Strict smallest-axis lower bound for ALL critical dimensions

Let 3<=a<=b<=c<=(a-1)(b-1), S=a+b-2, r=ceil(abc/(S+c)). Set

    nu=min{t in {1,...,a-1}: t(S-t)>=r}.

If this set is empty, all contractions H(-,-,z_l) vanish by (1). Since the z_l span C^c, K=0. Otherwise nu>=2: r>=a+b-2 follows by monotonicity in c and, at c=b, ab^2>(a+b-3)(a+2b-2). The latter difference with a=3+x,b=a+y is x^3+2x^2 y+3x^2+x y^2+5xy+4x+y^2+5y+6>0. Also r>=c+1 because S+c<=ab-1.

We first prove the arithmetic inequality

    r-c>=a-nu.                                             (2)

More generally let h0 be any integer 2<=h0<=a-1 with r<=R=h0(S-h0). Write u=a-h0>=1, y=b-a>=0, P=ab-R=u(u+y)+2h0. Then P-S=(u-1)^2+1+(u-1)y>0. The real upper endpoint for c is C=RS/P, because abc/(S+c)<=r<=R. If C<b there are no such parameters. The concave function f(x)=ab*x/(S+x)-x takes its minimum on [b,C] at an endpoint. At b,

    f(b)=(a-2)b(b-1)/(a+2b-2) > (a-2)(a-1)/3 >= u-1

for a>=4; for a=3 we have u=1 and f(b)>0. At C,

    f(C)=R(P-S)/P.

If u=1 this is positive. For u>=2, P-S>=u-1 and

    R-S-u+1=h0^2-4h0+3+(2h0-3)u+(h0-1)y >0.

Indeed at h0=2 this is u-1+y>0, and for h0>=3 all indicated terms are nonnegative with a positive term. Hence R>S+u-1 >= (u-1)P/(P-S). Therefore f(C)>u-1. Concavity yields f(c)>u-1 and r-c=ceil(f(c))>=u, proving (2) at h0=nu.

Now let nonzero H in K have multilinear ranks alpha_1,alpha_2,alpha_3, i.e. dimensions of its contraction images. Every nonzero contraction H(-,-,z_l) has matrix rank>=nu, and at least one is nonzero; thus alpha_1,alpha_2>=nu. If alpha_1=nu, a label with nonzero H(-,-,z_l) cannot also have nonzero projection of x_l into the effective first factor: otherwise its contraction matrix in alpha_1-by-alpha_2 supports has a nonzero left kernel vector and rank<=nu-1, contrary to (1). Thus every active third label is inactive in the first axis. Full spark bounds the number of inactive first labels by a-alpha_1=a-nu and the number of active third labels below by r-c+alpha_3. By (2) the latter is at least a-nu+alpha_3>a-nu, contradiction. Hence

    alpha_1>=nu+1                                          (3)

for EVERY admissible critical format, including the known exceptions as a necessary conormal restriction. In particular nu=a-1 forces full smallest-axis multilinear rank a in any nonzero conormal. This conclusion does not assert that a full-rank conormal exists. This strengthens the prior conditional activity-set obstruction in F042 by proving the decisive arithmetic condition throughout the critical range, with nu the marked (not unmarked) rank threshold.

For the second axis, alpha_2>=nu+1 whenever r-c>=b-nu by the same proof. A useful automatic case is 2nu<=a. In general if 2<=h0<=a/2, r<=R=h0(S-h0), we have r>=b+c-h0: apply concavity to f(x)-(b-h0-1) at b and C. At b the inequality ab^2/(S+b)>2b-3 (a>=4) gives f(b)>b-h0-1. At C, need (R-b+h0+1)(ab-R)>RS. For h0>=3 put P=ab-R=(a-h0)(b-h0)+2h0. The inequality (h0-1)P>=h0 S holds at a=b=2h0 (difference h0^2(h0-3)) and is nondecreasing in both a,b on a,b>=2h0. Therefore C=RS/P<=(h0-1)R/h0, while R-b+h0+1=(h0-1)R/h0+a-1. For h0=2, setting a=4+x,b=a+y gives positive difference 3x^3+4x^2 y+11x^2+x y^2+9xy+12x+2y+8. These prove the endpoint inequality and the claimed ceiling bound. Consequently

    2nu<=a implies alpha_2>=nu+1.                          (4)

For a>=4 the two smaller-axis ranks are always >=3 for any nonzero conormal: if nu=2 use (3),(4); otherwise alpha_1>=nu+1 and alpha_2>=nu>=3. Equations (2)-(4) apply with an unbounded nu, not merely rank two. No assertion is made here that rank two in the largest mode is excluded throughout the whole critical range.

## 3. Determinantal constraints on ALL multilinear ranks

For an arbitrary nonzero H with multilinear ranks k=(k1,k2,k3), its three contraction spaces W_i have dimension k_i and support in a k_j-by-k_l matrix space, where {i,j,l}={1,2,3}. Since W_i is contained in V_jl, the projective dimension theorem for the intersection of a linear (k_i-1)-plane and the projective determinantal variety of matrices of rank<=t gives the universal necessary inequalities, for each i and each 0<=t<=min(k_j,k_l),

    k_i <= (k_j-t)(k_l-t)+[t(n_j+n_l-t)-r]_+.               (5)

At t=0 this is k_i<=k_j*k_l. For positive t the determinantal codimension in the supported matrix space is (k_j-t)(k_l-t). If the intersection lower bound is positive in affine dimension, compare with Section 1's upper bound; otherwise the inequality is immediate. This includes minimum-rank matrix-space constraints: if nonzero matrices in V_jl have rank>=rho_jl, then k_i<=(k_j-rho_jl+1)(k_l-rho_jl+1). The possibility of rank-two contractions led to this more general bound; it is not a claim that all high-rank profiles are ruled out. All possible ranks, not just fixed small ranks, appear in (5).

## 4. Simultaneous contraction-rank incidence at ALL labels

Record for each label l the three integer ranks t^(l)=(t_1,t_2,t_3), where t_i is rank of the actual matrix contraction H_i(x_l^(i)). The support activity indicator t_i>0 means precisely that the effective projected input vector is nonzero. For every l, if t_i>0,

    t_i <= min(n_j-1,n_k-1,k_j-1_{t_j>0},k_k-1_{t_k>0}),
    t_i(n_j+n_k-2-t_i)>=r.                                 (6)

This follows from the marked conditions and annihilation of both effective projected vectors. Full spark gives # {l:t_i^(l)=0}<=n_i-k_i.

Define sigma_i(0)=k_i, and for a positive allowed t define

    sigma_i(t)=[k_i-D_jk(t)]_+.

For fixed H satisfying the intrinsic contraction rank-locus bounds inherited from Section 1, its affine input set of contraction rank t has codimension at least sigma_i(t). Indeed its linear contraction map has kernel dimension n_i-k_i and image inside V_jk; the image rank<=t locus dimension is <=min(k_i,D_jk(t)) for t>0. Zero contraction means precisely membership in the kernel. These are intrinsic bounds on H, even though its support and its rank strata depend on the marked factors. The class of tensors satisfying these bounds is constructible by the algebraic fiber-dimension theorem (or stratify ranks of the contraction maps and the rank-locus family). We count only that class when taking incidences over H.

For a fixed allowed triple t, define

    C(t)=max_i {sigma_i(t_i)+max(t_i,sigma_j(t_j))+max(t_i,sigma_k(t_k))}.       (7)

The space of singular triples of H with exactly this contraction-rank profile has codimension at least C(t) in the affine input product. Proof: fix x^(i) of rank t_i; the other two factors belong to the corresponding left and right kernels of dimensions n_j-t_i and n_k-t_i, AND belong to their own rank strata of codimensions sigma_j,sigma_k. For fixed x^(i), the product of these two intersections has dimension at most n_j+n_k-max(t_i,sigma_j)-max(t_i,sigma_k). The third tangent equation can only decrease it further. Add the bound on x^(i), then take the maximum over i. This works also for t_i=0. No independent counting of overlapping equations is asserted.

## 5. Coupled parameter savings from independent low-rank slices on all three axes

The space of projective tensors of multilinear ranks k has dimension

    P(k)=k1*k2*k3+sum_i k_i(n_i-k_i)-1.                    (8)

Indeed choose the three support subspaces in the dual factors, then a concise core tensor. This naive parameter bound can be reduced using ALL the marked contraction ranks. Sort the r ranks for axis i nondecreasingly, including zeros. Let tau_(i,j) be the (n_i-k_i+j)-th order statistic for j=1,...,k_i (1-based). These thresholds are positive by full spark. For the first n_i-k_i+j original labels the projected images span at least j independent effective vectors: the original vectors are independent and projection has kernel dimension n_i-k_i. A greedy choice by increasing rank therefore gives k_i independent effective input vectors with contraction ranks bounded by the respective tau_(i,j). No assumption that low-rank contractions are generic independent matrices is used.

Now choose a permutation pi of the three axes and integers p_i with 0<=p_i<=k_i. For each axis choose its first p_i independent low-rank slices as above. At step h along this order, let u_h,v_h be the two OTHER effective dimensions after subtracting the numbers p in already processed axes. Define the savings

    L(pi,p)=sum_(h=1)^3 sum_(j=1)^(p_(pi_h))
       { [u_h-tau_(pi_h,j)]_+ [v_h-tau_(pi_h,j)]_+ -(k_(pi_h)-1) },
    Lambda=max_(pi,p) L(pi,p) >=0.                         (9)

Claim: among tensors of rank profile k satisfying existence of the above independent low-rank slices, the projective parameter dimension is at most P(k)-Lambda. To prove this for any fixed pi,p, parameterize their input lines in the effective factors, of dimension at most sum_i p_i(k_i-1), with independence open. A change of coordinates in each effective factor makes the chosen vectors coordinate axes. In the first group of slices impose their full rank upper bounds. For the next axis impose the rank bounds only on the remaining coordinate block after removing the first group's slice indices, and similarly in the third axis after removing both preceding groups. Every restricted slice has rank at most its original threshold. These are constraints on DISJOINT coordinate slabs of the core tensor, so their determinantal codimensions add exactly: at step h each contributes [u_h-tau]_+[v_h-tau]_+. A rank bound is vacuous if tau>=min(u_h,v_h). Adding parameter dimensions for the chosen lines and support planes proves the upper bound. Taking the best finite choice proves (9). The coordinate slabs are disjoint, so this is not unjustified summation of ranks of the original three overlapping systems. Choosing nonzero p in only one axis gives the earlier one-axis saving sum_j[(k_j'-tau)(k_l'-tau)-(k_i-1)]_+ as a lower bound on Lambda. We do not claim a strict joint gain in every actual sample.

## 6. Global theorem for every dimension and every rank profile

Let delta=dim K for generic r triples, with delta>0. Then there are a multilinear rank profile k and a list of r integer contraction-rank triples t^(l), satisfying (5),(6), all full-spark activity constraints, and

    (delta-1)+sum_l C(t^(l))+Lambda(k,t) <= P(k).            (10)

In particular the same inequality without delta-1 is necessary for existence of a nonzero generic annihilator. Conversely, if ALL profiles and lists are excluded by (5),(6),(10) with delta=1, K=0. This last statement is a sufficient criterion for the original surjectivity, not an equivalence between feasibility of the numerical inequalities and existence of a conormal.

Proof: for each fixed possible integer profile and list, use the intrinsic class of H from Sections 1,4,5. Over a fixed projective H the r triples vary independently in their indicated singular rank strata, whose product dimension is at most r*sum n_i -sum C. The total incidence dimension is at most that number plus P-Lambda. This uses fiber dimension over H, not conditioning on a fixed generic H independently of the labels. The full incidence of actual conormals over the nonempty generic-factor open has projective fiber dimension delta-1. Partition into the finitely many integer rank profiles and lists. Some constructible stratum has dimension at least r*sum n_i+delta-1 and dominates factor space; one can see this by taking a maximal-dimensional component over the generic point, or by finite partition of the generic projective fiber. Its intrinsic rank-locus and activity properties follow on that same generic open. Comparing the dimension upper bound proves (10).

This is a uniform global incidence obstruction for arbitrary a,b,c and arbitrary high/low ranks, not a family-building method. It strengthens the earlier F043 rank-incidence approach with exact pair low-rank dimension bounds, labelwise simultaneous rank profiles, and parameter savings from independent low-rank slices of the unknown conormal itself. The formula does NOT establish that the integer conditions are infeasible for every critical format. For example, (a,b,c)=(10,11,12), expected r=43, k=(10,11,12), all t^(l)=(10,9,9) satisfies these necessary constraints, with P=1319, sum C=860, Lambda=0. This is an abstract admissible profile, NOT an actual conormal or evidence of defect. It demonstrates that the current counting alone cannot close the conjecture. Even high-support ranks on the smallest axis can survive. Do not claim progress by constructing more sparse families or by treating feasibility as defect.

## 7. Exact structural target for the remaining high-rank case

At a mark l where the three effective inputs are nonzero, let M(z)=H(-,-,z) on the two effective supports, and t=rank M(z_l). The two tangent arms force x_l and y_l to lie in the left and right kernels of M(z_l). The third arm is precisely that the rank-one covector x_l tensor y_l annihilates the linear image of M. At a rank-t matrix, the conormal space to the determinantal variety of rank<=t is the tensor product of the two kernels. This is the usual block-chart calculation: in a chart with an invertible t-by-t pivot, the rank condition is vanishing Schur complement, whose linearization at a rank-t coordinate block is vanishing complementary block. Thus a nonzero decomposable conormal annihilating the whole linear pencil gives nontransversality at that mark. In square effective supports k-by-k and rank k-1, the two kernels are lines, the adjugate is a nonzero scalar times their decomposable covector, and the third arm is equivalent to vanishing of the differential of det(M(z)) at z_l (Jacobi formula). These are identities, not a claim of general independence of the singularity conditions. If det is identically zero, that case needs separate treatment.

The genuine remaining target is to bound/characterize the parameter strata of such linear matrix systems having these marked nontransverse intersections simultaneously at r GENERIC factor triples, especially the high-rank strata surviving (10). Merely counting dimensions of all tensors, applying (10) on finite ranges, or exhibiting unbounded families will not prove this target. A proof eliminating all surviving strata would establish the desired generic rank uniformly. This elimination remains unproved. No new sufficient infinite family or claimed universal induction is provided in this session.

## 8. Executed checks and scope

`audit.py`, Python 3.13.5, NumPy, Numba, SymPy, exact integer and modular arithmetic. Four symbolic positive-polynomial checks. Arithmetic: 33,465 endpoint/interior sample checks for the half-width threshold implication, 30,000 random critical tuple attempts with 29,991 existing marked-rank thresholds for the new strict smallest-axis implication, 15 of those with twice threshold <=a; complete 58,276 sorted critical tuples with 4<=a<=20,b<=30, of which 56,199 have a marked threshold and all satisfy r-c>=a-nu, and 6,575 satisfy the half-width implication. These checks supplement the mathematical proof, not replace it; no generic-rank coverage percentage is inferred.

GF1009/1013: 30 actual tangent matrices, rank and transpose, six full and 24 with sampled nonzero conormals (many deliberately below expected rank); 456 sampled nonzero actual conormal tensors and 2,862 marked contraction-rank profiles satisfy the numerical necessary conditions with delta=1, including 62 positive one-axis parameter savings. Maximum one-axis saving six. Joint saving never strictly exceeded the one-axis bound in these sampled small systems. Known exceptional 3x3x3 r4, 3x5x5 r7 and 3x7x7 r10 have nullity one at both primes and survive the necessary criteria, as they should. These finite checks are sanity tests, not a proof of characteristic-zero necessity. No generic rank conclusion drawn from finite-field rank deficiency.

The first exploratory run failed on a factor list that was not full spark; kept `audit_initial.py` and `audit_initial.log`. The screened intermediate run discarded non-full-spark inputs; kept `audit_screened.log`. Final run rejects only non-full-spark factors, checked by all maximal subset determinants, BEFORE computing the Jacobian; 17 such resamples, no retries conditional on Jacobian rank or on the profile inequalities. All final completed tests PASS. `audit.log` also records the abstract high-rank surviving profile, deliberately not classified as an actual normal. No new Lean/lake available locally, no active Lean change or official submission, no old-repository writes.

Sources: Friedland https://arxiv.org/abs/0805.3777 ; formal target https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/Arxiv/%C2%AB0805.3777%C2%BB/TensorRank/ ; Left to Solve https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical ; Abo–Ottaviani–Peterson https://arxiv.org/abs/math/0607191 ; standard rank factorization, projective dimension theorem and fiber dimension theorem, with the required applications proved above. Prior ledger F042–F045 and explicit starting blob recorded; no full independent priority search.
