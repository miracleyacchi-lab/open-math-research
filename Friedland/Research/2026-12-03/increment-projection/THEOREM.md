# Rank-increment projection and the last-four bridge for Friedland

Research checkpoint 2026-12-03 JST. GitHub communication remains suspended. This note develops a new-to-this-work argument from the generic tangent-annihilator space; it does not claim literature priority or a solution of the whole Friedland conjecture. All general statements below are proved over characteristic zero (specifically C). The finite-field runs are separate exact rank certificates and regression checks.

## 1. Setup

Let A,B,C have dimensions a,b,c. Let E=A⊗B⊗C, N=abc, d=a+b+c−2, and let T_i be the affine tangent space to the cone of rank-one tensors at a general nonzero decomposable tensor x_i⊗y_i⊗z_i. Explicitly

    T_i = A⊗y_i⊗z_i + x_i⊗B⊗z_i + x_i⊗y_i⊗C.

Write S_m=sum_{i=1}^m T_i, f(m)=dim S_m for general choices, and K_m=S_m^perp ⊂ E*. Write k_m=N−f(m) and p_{m+1}=f(m+1)−f(m). By Terracini (or the generic differential rank of the sum map in characteristic zero), R=grank_C(a,b,c) is the first m with f(m)=N. All simultaneous generality claims mean nonempty Zariski opens; in particular the finitely many rank conditions at a fixed collection of marks can be intersected.

For p≥1 define

    F(p) = max { u v w : 1≤u≤a, 1≤v≤b, 1≤w≤c, u+v+w−2≤p }.

This is an elementary integer budget, with F(1)=1, F(2)=2, F(3)=4 when a,b,c≥2.

## 2. Projection dimension inequality and the saturated case

**Theorem 1.** Let L⊂A*⊗B*⊗C* be a nonzero linear subspace of dimension k. At a general point x⊗y⊗z, let p denote the rank of evaluation of L on the affine tangent space T(x,y,z). Then

    k ≤ F(p).                                              (1)

Moreover, if a,b,c≥2, p≥3, and k=F(p), then L contains nonzero tensors of flattening rank one along at least one factor. In fact every member of a suitable basis has rank-one flattening along a common axis. Consequently if L contains no nonzero tensor of flattening rank one along ANY of the three axes, then

    k ≤ F(p)−1 for p≥3.                                   (2)

In particular p≤3 forces k=p under this latter hypothesis, and k≤4 forces p=k. The word flattening refers to a one-factor-versus-other-two matrix rank, not necessarily to CP rank one.

Proof of (1). The linear system L defines a rational map

    phi: P(A)×P(B)×P(C) --> P(L*)

by evaluation on x⊗y⊗z, where defined. Its image closure Y is irreducible and linearly nondegenerate in P(L*): a containing hyperplane would mean that a nonzero trilinear form of L vanishes on every decomposable tensor. The corresponding affine evaluation map has generic differential rank p (its differential is precisely evaluation on T); its nonzero radial direction gives the projective rank p−1. In characteristic zero this equals dim Y, by the generic differential rank theorem. At a general point where the differential has this rank, select p−1 independent images of tangent vectors, each taken in one of the three factor tangent spaces. This selection is possible because those factor tangent spaces span the domain tangent space. Suppose their counts are u−1,v−1,w−1 respectively. Choose projective linear subspaces through the chosen point in the three factors with these tangent directions (equivalently choose the corresponding vector subspaces U,V,W of A,B,C). Then u+v+w−2=p. The restriction of phi to P(U)×P(V)×P(W) still has differential of rank p−1 at that point, hence its image closure is all Y. The linear restriction map

    L -> U*⊗V*⊗W*

is injective: any nonzero form in its kernel would give a hyperplane containing the restricted image and therefore Y. It follows that k≤uvw≤F(p).

Proof of equality assertion. Suppose k=F(p). The selected u,v,w attain the maximum, and the restriction map is an isomorphism. Choose a basis of L restricting to the standard full basis of trilinear monomials on U,V,W. In this basis Y is exactly the Segre variety of P(U)×P(V)×P(W), because the restricted map is the full Segre embedding and is dominant onto Y. Thus the array H_{ijl}(x,y,z) of the chosen basis polynomials has rank one at general x,y,z, and the corresponding flattening minors vanish identically in the polynomial ring R0=C[x_1,...,x_a,y_1,...,y_b,z_1,...,z_c]. These entries are multihomogeneous of multidegree (1,1,1).

We use the following elementary polynomial factorization fact, including its proof. A nonzero polynomial array with all flattening rank-one minors zero factors as

    H_{ijl}=g P_i Q_j R_l

where g is a polynomial and P,Q,R are polynomial vectors. Work first over the fraction field of the UFD R0. Choose a nonzero column in the first flattening and divide its entries by their gcd to obtain a primitive vector P. Every column is a fraction-field multiple of P. The multiplier is a polynomial: if a denominator prime survives after reducing the fraction, it must divide every entry of P, contrary to primitivity. This writes H_{ijl}=P_i B_{jl} with polynomial entries. All 2×2 minors of B vanish (use any i with P_i nonzero). Apply the same primitive-column argument to B, giving B_{jl}=Q_j C_l, and extract the gcd of C to obtain g R_l. All entries of the original array are nonzero polynomials because they are basis vectors. Factors of a multihomogeneous polynomial in a polynomial ring with the indicated nonnegative multigrading are themselves multihomogeneous: apply maximum and minimum degree additivity separately in each variable block, using that the ring is a domain. It follows that all P_i have the same block multidegree, all Q_j the same, all R_l the same, and their multidegrees together with that of g sum to (1,1,1).

When a vector has at least two components, its multidegree cannot be zero, because otherwise its components are constants and the H basis would be linearly dependent. For p=3 the maximizing triple is a permutation of (2,2,1). For p≥4 all maximizing triples have all components ≥2: the product is increased by transferring a unit from a component ≥3 to one equal to 1, and such a component ≥3 would exist if one were 1 (the budget is saturated, unless all dimensions are reached; in either case the sum is ≥6). Since a,b,c≥2 this transfer is allowed. Hence at least two vectors in the factorization have positive multidegree. Among at least two positive block degrees distributed across exactly three units, at least one vector must use exactly one variable block, with degree one. All other factors are independent of that block. Each basis polynomial H_{ijl} is then a nonzero linear form in that block times a nonzero bilinear form in the other two blocks. It has flattening rank one in that axis. This contradicts the no-rank-one-flattening condition and proves (2). For p≤3, the budgets 1,2,4 and the excluded equality at p=3 give k≤p; always p≤k. If k≤4, p<k would force p≤3, so p=k. QED.

The bound (1) is sharp without the condition: take L to be the full tensor product of three fixed subspaces of linear forms of the maximizing dimensions. This yields k=F(p), and the generic tangent evaluation rank is exactly u+v+w−2=p. No claim that (2) is sharp for actual tangent-annihilator spaces is made.

Applied to L=K_m, p is exactly p_{m+1}: the rank of the pairing of S_m^perp with a new tangent equals the dimension gained by adjoining that tangent. This conclusion does not presume that S_m has its expected dimension.

## 3. Exact rank-one-flattening test and its all-format exclusion one step earlier

For an axis of dimension u, let the other dimensions be v,w. Assume m≥u−1. A nonzero rank-one flattening tensor in K_m along this axis is a trilinear form H(x,y,z)=L_0(x)M(y,z) with nonzero L_0 and M. For a general tuple of marks, such a form exists **if and only if**, with t=m−u+1,

    max(0,v−t) max(0,w−t) > m−t.                          (3)

Indeed the independent marks in the u-dimensional factor ensure that a nonzero linear form vanishes on at most u−1 of them. For every mark M(y_i,z_i)=0 is forced by varying the u-factor. At at least t marks with L_0(x_i)≠0, M must additionally kill both the corresponding marked v- and w-factors in its left and right kernels. Choose any subset of t such marks. Its quotient matrix dimensions are (v−t)_+,(w−t)_+. The remaining m−t simple pair evaluations on that quotient matrix space are general independent conditions up to its dimension: for any fixed subset, this follows by first choosing the t marked factors and then specializing the remaining projected pairs to distinct coordinate pairs as needed. Thus a nonzero M requires the strict inequality in (3). Conversely choose a subset of t marks, take a nonzero L_0 vanishing on the complementary u−1 marks, and take a nonzero M in the stated quotient kernel if the inequality holds. All tangent conditions then hold. The general rank statements for every subset can be imposed simultaneously because there are finitely many subsets. This proves the exact criterion, including the cases t≥min(v,w). It extends the simple target-rank exclusion used in earlier research, rather than assuming it at an earlier m.

**Theorem 2 (one step before the expected rank).** Let

    4≤a≤b≤c<(a−1)(b−1),
    r0=ceil(abc/(a+b+c−2)).

For general r0−1 marks, K_{r0−1} contains no nonzero tensor of flattening rank one along ANY factor. The same holds at all later m.

Proof. Put B0=(a−1)(b−1), s=a+b−2, d=s+c, e=B0+1−c≥2. For the largest axis u=c, t=r0−c=ceil(ce/d). First t≥2. Indeed if t=1, c(e−1)≤s<2c, so e=2 and c=B0−1≤s. But

    B0−1−s=(a−2)(b−2)−2≥2,

contradiction. If t≥a, criterion (3) fails immediately. Otherwise 2≤t≤a−1, and e≤t(s+c)/c<3t, so e≤3t−1. For t=2, (t−1)(s−t+1)=s−1≥5=3t−1. For t≥3, s≥2t, hence (t−1)(s−t+1)≥t²−1≥3t−1. Thus

    e≤(t−1)(s−t+1),
    (a−t)(b−t)−(c−1)=e−(t−1)(s−t+1)≤0.

This excludes (3) for the largest axis since m−t=c−1. For any axis u, the left side of (3) divided by its right side at m=r0−1 is

    P(u) = (u+v−r0)_+ (u+w−r0)_+/(u−1).

Compare axes u≤v with the third axis w. The common nonnegative factor is (u+v−r0)_+. The function (x+w−r0)_+/(x−1)=max(0,1−(r0−w−1)/(x−1)) is nondecreasing for x≥2 because r0≥c+2>w. Consequently P(u)≤P(v); P(c)≤1 implies all axes fail (3). For m≥r0−1, add further general marks: the annihilator shrinks and cannot gain rank-one-flattening tensors. QED.

The strict critical-boundary hypothesis is essential to this assertion at r0−1. At c=B0, r0=c+1 and (3) holds on the largest axis with t=1, since (a−1)(b−1)=c>c−1. This is not a counterexample to the conjecture (the boundary is known).

## 4. The last-four bridge, and a quantitative bound on the number of remaining terms

**Corollary 3 (last-four bridge).** Under the hypotheses of Theorem 2, if the generic tangent-span corank k_{r0−1}≤4, then R=r0. More generally, at any m≥r0−1, k_m≤4 implies S_{m+1}=E. Indeed if k_m>0, Theorems 1–2 give p_{m+1}=k_m, hence the next tangent spans the remaining quotient. If k_m=0 no addition is necessary. At m=r0−1 the dimension lower bound forces k_m≥1 and R≥r0, so equality follows.

This is an unconditional implication for the entire critical interior with a≥4. A useful sufficient condition for its premise is a tangent-span witness of rank (r0−1)d together with 1≤N−(r0−1)d≤4. The theorem itself is not restricted to the case of full independence at r0−1. The premise is not known uniformly; in particular at a perfect format N=r0 d the dimension lower bound on k_{r0−1} is d, and the four-dimensional bridge cannot apply for a≥4.

### Strict increment stationarity (known input, not a new theorem)

We use the Stationarity Lemma of Blomenhofer–Casarotti, *Nondefectivity of invariant secant varieties*, arXiv:2312.12335, Lemma 3.2. Here is the special argument needed. Generic increments p_j are nonincreasing, by adjoining a tangent to a larger subspace and comparing dimensions. If p_j=p_{j+1}<d while S_{j−1} is proper, fix a general new tangent T and general j−1 previous tangents. Then dim(T∩S_{j−1})=d−p_j>0 and adjoining one more previous tangent does not increase this intersection. Replacing any one of the j−1 previous tangents by an independent general tangent, the intersections for the two choices are both contained in the intersection for their union and have equal dimension, so are equal. Successive replacements show for a fixed general T that the intersection is independent of general previous choices. It lies in the intersection of all general S_{j−1}, a subspace invariant under GL(A)×GL(B)×GL(C). The tensor representation is irreducible (one may use independent diagonal scalings to isolate coordinate tensors and permutations to obtain all coordinate tensors). Since S_{j−1} is proper, this invariant intersection is zero. Contradiction. Thus positive increments below d strictly decrease until fullness. This is the known stationarity argument specialized to Segre, not a literature priority claim.

**Corollary 4 (tail bound).** Under Theorem 2, for m≥r0−1 let h=R−m>0 be the remaining number of terms (when m<R). If h≥2, then

    k_m ≥ h(h+1)/2 + 2(h−1).                              (4)

Proof. Since h≥2, R>r0 and f(r0)<N. Thus p_{r0}<d; otherwise all earlier increments equal d, giving f(r0)=r0 d≥N. All increments from r0 through R are positive, below d, and strictly decreasing by stationarity. At step R−1, the residual corank before that step is k_{R−2}=p_{R−1}+p_R>p_{R−1}; R−2≥m≥r0−1. The rank-one exclusion applies there, and Theorem 1 says p≤3 implies k=p. Hence p_{R−1}≥4 and p_R≥1. Reading the h increments backward they are at least 1,4,5,...,h+2. Their sum is 1+4+...+(h+2)=h(h+1)/2+2(h−1). QED.

This gives an upper bound on R from any proven upper bound on k_m: for k_m>0, h≤floor((sqrt(8k_m+41)−5)/2), with h=1 allowed (the formula gives 1 for k_m=1..4); if k_m=0 then R≤m. For example k_m≤4,9,15,22 imply at most 1,2,3,4 further terms. This strengthens the basic triangular-tail argument from stationarity alone. It does not force h=1 for arbitrary k_m and does not settle the perfect case.

One coarse entirely unconditional rank bound follows as well: if R>r0 then p_{R−1}≥4, and positive increments below d preceding the last are distinct integers in [4,d−1]; the last increment is at least 1. Since N=sum_{j=1}^R p_j,

    R d−N ≤ (d−4)(d−3)/2 + d−1,
    R ≤ max(r0, floor((N+(d−4)(d−3)/2+d−1)/d)).           (5)

This is just a general fallback bound, not claimed to improve all known tensor-specific bounds. The useful feature of (4) is that it incorporates an actual corank certificate, including one obtained via the preceding research's mixed graphs or pencil chains.

## 5. Exact execution results, what they prove and what they do not

Run `python verify.py bridge replay curves extremal` and `python verify.py arithmetic`. Uses NumPy int64 and Numba elimination, with all operations reduced modulo p; the products in the tested matrix sizes fit int64. The fixed bridge coefficient arrays are stored in `bridge_witnesses.npz` and replay is available independently of the random generation.

- Arithmetic: 629,388 nonboundary ordered critical formats 4≤a≤30,a≤b≤60, and all 1,888,164 oriented rank-one exclusions at m=r0−1 agreed with (3). 1,188 critical-boundary formats were separately tested, and all have rank-one flattening by the largest-axis criterion. Among the interior formats, 6,313 have 1≤N−(r0−1)d≤4; this is ONLY a count of potential bridge applications conditional on independence at r0−1. It is NOT a count of solved formats. The proof of Theorem 2 does not depend on this finite range.
- Bridge witnesses: 14 formats, each over GF(1009) and GF(1013), all 28 tests attained the parameter-count tangent rank (r0−1)d, leaving at most 4. All succeeded on the first generated tuple. Both primes' witnesses replayed. Four small cases also used the original unreduced Jacobian with reversed row/column order and direct addition of a final rank-one tangent.
- Exact bridge table (format; r0; remaining corank at r0−1):

    (5,5,9);14;4
    (6,8,8);20;4
    (5,7,22);25;2
    (6,6,23);26;3
    (5,9,22);30;4
    (5,8,26);29;4
    (7,7,25);34;4
    (8,8,22);40;4
    (5,11,29);38;4
    (6,13,21);44;4
    (8,8,31);45;4
    (10,10,23);57;4
    (7,13,23);52;2
    (5,20,25);53;4

  A finite-field rank lower witness lifts to C by taking integer representatives of the factor coordinates: a nonzero minor modulo p is nonzero over the integers. Since each rank-one tangent has dimension at most d, the lower witness matching (r0−1)d certifies the exact GENERIC rank at r0−1 over C. Corollary 3 now proves the original generic-rank equality for these formats. We do not count these as 14 newly solved problems, since other methods and previous work can overlap.
- 24 nested sampled tangent rank curves (12 formats, two primes) checked 260 increment inequalities, including 16 checks of the strengthened product budget in its applicable range, and confirmed the strict-decrease pattern in these samples. The known defective three-factor examples (3,3,3),(3,5,5) are included only as regression examples. No generic upper rank bound is inferred from a sampled finite-field deficiency. Theorem 1 uses characteristic zero; finite-field tests are not a proof of its characteristic-p analogue.
- 10 saturated examples checked k=F(p) for explicit full products of subspaces of linear forms in dimension 4×4×4, verifying that the basic inequality cannot be improved without an additional condition.
- Replay computes the same reduced rank from saved factors (28 cases); four small cases additionally evaluate the original full Jacobian rather than using the reduction. The reduction is exact: first impose the r independent scalar pair conditions on every slice, leaving (ab−r)c coordinates; evaluate the two remaining tangent directions on these slices. The rank is rc plus the reduced rank, with the transpose/flattening conventions in verify.py.

## 6. Lean and remaining proof obligations

`IncrementProjection.lean` contains supplementary arithmetic candidates for the exclusion inequalities, axis comparison, and the strengthened tail bound. They use no sorry/admit or new axioms. `check_lean.sh` is an offline local checker to run in an existing Mathlib project. It does not constitute a complete formalization of the projection argument, the rank-one polynomial factorization, Terracini, stationarity, or the original conjecture. We have no Lean executable in the producing environment; report compilation as unverified. No GitHub API, fetch, push, PR, or other repository communication is performed.

Next decisive target: strengthen the projection bound for genuine tangent-annihilator spaces when k<F(p) but still k>p. The saturated equality argument excludes a whole class of possible small-dimensional images; it does not exclude an image of dimension p−1 in P^(k−1) for 5≤k<F(p), nor the large corank at perfect formats. For a universal proof at r0, one must prove p_{r0}=k_{r0−1} without the small-corank hypothesis (or construct a full-rank witness uniformly). The 6,313 conditional candidates and the 14 certificates do not solve that problem. No probability or percentage of completion is inferred.

## References

- S. Friedland, *On the generic and typical ranks of 3-tensors*, arXiv:0805.3777, https://arxiv.org/abs/0805.3777 (the conjecture and tangent formulation).
- Blomenhofer and Casarotti, *Nondefectivity of invariant secant varieties*, arXiv:2312.12335, Lemma 3.2 (stationarity argument). https://arxiv.org/abs/2312.12335 and https://ir.cwi.nl/pub/34766/34766.pdf .
- Earlier local compression and pencil-chain notes, as saved in this research. The stationary-increment property is explicitly attributed to the existing literature. The projection inequality, equality analysis and applications here have not been subjected to an exhaustive novelty search.
