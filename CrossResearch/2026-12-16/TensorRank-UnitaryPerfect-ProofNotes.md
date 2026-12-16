# Tensor rank and unitary perfect numbers — proof notes, 16 December 2026

AI-generated research notes for public scrutiny. No priority, peer review, Lean acceptance, or solution of the remaining full classification problems is claimed. All tensor statements below are over the complex numbers. The literature audit concerns the cited results, not every publication. The idealized cost calculation below does not require the full arithmetic comparison theorem.

## A. Maximal rank. Amplification in arbitrary order with optimized rounding

Write M for maximum ordinary rank and g for generic rank, in a specified format. For d ≥ 3, integers n_i ≥ 1 and k ≥ 1,

    M(k n_1,...,k n_d) ≤ (k^(d−1)+k) g(n_1,...,n_d).

This extends the argument of [Buczyński and Michałek, Lemma 3.1, Proposition 3.2](https://arxiv.org/abs/2611.34052). Use coordinatewise multiplication of d−1 inputs in A = C^k. Write its structure tensor in the coordinate basis, then in a basis of units u_i given by the columns of I+J with J all ones, using the dual basis on the inputs. The first expansion has k terms. The second has k^(d−1) terms with last vector equal to the product of the d−1 chosen units. Subtract them. The resulting pure terms sum to zero. When the output leg is omitted the partial products span by the dual basis property. When any input leg is omitted, fixing the remaining input indices yields an output basis as the missing index varies, since the fixed factors are units.

The length is minimal under these simultaneous spanning conditions. Flattening the zero sum gives UV^t=0 with ranks k^(d−1) and k respectively (the latter follows from spanning after omitting a different leg). Thus the number of columns is at least their sum. This does not constrain unrelated methods of bounding M.

At r=g the sum of r pure tensors is a dominant polynomial parametrization, with surjective differential somewhere by characteristic zero. Multiply each term by every auxiliary term, grouping corresponding legs. Their sum is zero. In the derivative varying leg i the other auxiliary legs span their entire product by construction. Hence the new derivative contains every old tangent arm tensored with the full auxiliary space. It is surjective. The submersion theorem puts a neighborhood of zero in the image. Scaling gives the asserted global rank bound.

**Rounding refinement.** For fixed d ≥ 3 and real a_i > 0, let c=prod(a_i)/sum(a_i). Then

    M(floor(a_1 n),...,floor(a_d n))
      = c n^(d−1) + O_{d,a}(n^(d−2+1/(d−1))).

Choose k=ceil(n^(1/(d−1))) FIRST and m_i=ceil(a_i n/k), h=n/k real. By [Blomenhofer and Casarotti, Theorem 4.8](https://arxiv.org/abs/2312.12335) at multidegree (1,...,1), g(m) ≤ prod(m_i)/(sum(m_i)−d+1) + sum(m_i)−d+1. Thus g(m) ≤ c h^(d−1)+O(h^(d−2)), since d≥3. Project the amplified format onto the requested one. Its bound exceeds the leading term by at most O(k n^(d−2)+n^(d−1)/k^(d−2)), giving the stated exponent. The dimension count gives the lower bound c n^(d−1)+O(n^(d−2)). In order four the error exponent is 7/3. The order-three exponent 3/2 is already in Buczyński–Michałek. No claim that the higher-order consequence is absent elsewhere.

## B. All-order slicing criterion for secants and generic identifiability

This is a specialization of [Abo–Ottaviani–Peterson induction](https://arxiv.org/abs/math/0607191), using the shared-parameter argument in the [Friedland workstream](https://github.com/miracleyacchi-lab/open-math-research/commit/b620ca32733ff9acba491b58f05e70c311a63c97).

Let W be a tensor product of d−1 spaces, d ≥ 4, of dimensions at least 2. Write P=dim W, s=sum(n_i−1) on these first d−1 axes, and let b be the last dimension. For 1 ≤ r ≤ P put t=floor(r/b), u=ceil(r/b). Suppose for j=t,u the general j affine Segre tangent spaces in W span dimension min(P,j(s+1)), using dimension zero at j=0. Then the affine differential rank for r points in W ⊗ C^b is at least

    (b−v) min(P,r+ts) + v min(P,r+us),  v=r−bt.

Indeed assign t or u points to each last-axis basis vector. In every slice all r projected pure points occur by varying the last leg. For a slice with j owners we get their full W tangents plus r−j independent general choices of pure vectors modulo that span, up to saturation, because pure vectors span W. Each slice requires one nonzero minor on the SAME parameter space of r pure points. The product is a nonzero polynomial, so the local choices work simultaneously. Different slices are in direct sum.

In particular if r+us ≤ P or r+ts ≥ P the expected rank min(Pb,r(b+s)) is attained. In the intermediate case the loss in this specific construction is exactly min(v(r+us−P),(b−v)(P−r−ts)); it does not prove actual defectivity. These counts are attained within the prescribed allocation because every j-owner slice has the matching elementary upper bound. The hypothesis holds for u ≤ min n_i by diagonal points with disjoint radius-one Hamming neighborhoods, and also in the nondefectivity range of Blomenhofer–Casarotti. At r=ceil(Pb/(b+s)) saturation proves the generic rank. At r=floor(Pb/(b+s)) independence proves all lower secants nondefective by deleting points. If both pass, all secant dimensions follow. This includes the prior family b=n^(d−2)−(d−1)(n−1), r=nb, n≥3.

For any independent subabundant r-tuple in this argument, generic h-identifiability follows for 1≤h≤r−1 by [Massarenti–Mella, Theorem 1.5](https://arxiv.org/abs/2210.13524). The actual dimension condition is (h+1)(b+s) ≤ Pb. The Segre Gauss map separates points: in coordinates based at x its affine tangent has support in distance ≤1 from x. A pure y in this tangent differs from x projectively in at most one factor, and if one differs, varying another gives a tangent vector outside the first tangent. For (3,5,11,97) and h=141 the dimension condition fails (142·113 > 16005). The prior separate stacked-Hessian computation is needed there, using [Chiantini–Ottaviani–Vannieuwenhoven, Proposition 2.4](https://arxiv.org/abs/1403.4157). Exceeding their 15000 cutoff alone proves no historical novelty.

## C. Asymptotic rank, Strassen and spectrum

Correction to the earlier open-status assessment. The [square exponent preprint, consequences](https://github.com/openai/math/blob/main/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/build/consequences.tex) explicitly gives the tight counterexample. Its [formalization scope](https://github.com/openai/math/blob/main/lean/docs/107.md) is published. We have not replayed this external proof. Using its conclusion, matrix multiplication T_n has asymptotic rank n^(9/4) for n≥2, exceeding every one-leg flattening rank n². The weights i−Bj, Bj−B²k, B²k−i for B>n are injective on their respective legs and sum to zero on the support. Hence the original universal tight conjecture fails under the quoted result. No independent disproof is claimed.

Here is a consequence for every dimension D≥4. Take n=floor(sqrt(D)), m=D−n², and S_D=T_n ⊕ diagonal_m. Shift the weights on the additional diagonal entries to (L+j,L+j,−2L−2j) for L larger than all absolute old weights. This gives a tight concise format (D,D,D). By spectral duality, every spectral point f satisfies f(S_D)=f(T_n)+m. Hence its asymptotic rank is n^(9/4)+m>D. More generally for nonconstant polynomials p_i with nonnegative integer coefficients, on the direct-sum and product semiring generated by T_n the joint values are precisely

    (p_1(x),...,p_l(x)),  n² ≤ x ≤ n^(9/4).

Indeed the upper endpoint follows above. The lower endpoint n² follows from the classical asymptotic subrank of matrix multiplication (tight support with uniform marginals, Strassen's tight support theorem), and the intervening values from [Vrana–Zuiddam, Theorem 1.1](https://arxiv.org/abs/2611.34664). Thus these are consequences of prior results. They do not classify the full spectrum. The previous finite-difference argument for truncated multiplication is a familiar border-rank construction. The alternating determinant calculation provides only a constant-factor gap after taking powers, already insufficient for the asymptotic question.

For the [arithmetic tensor geometry](https://github.com/openai/math/tree/main/preprints/Arithmetic-tensor-geometry-December-11-2026) cost of products of shared indices, integrate cut weights over projection thresholds and directions. Cauchy's perimeter formula gives cost ≤ half-perimeter of all legs times the largest log flattening rank. Coalescing points on opposite sides of an optimal cut shows equality in the supremum. For the triangle of three wires of dimension n this gives exactly 2 log n after normalization. The above matrix multiplication value is (9/4) log n. Thus the exact planar cost misses a gap of (1/4) log n, growing linearly on powers. This says nothing against stronger arithmetic comparison with simultaneous local errors.

## D. Erdős 1052. An adaptive bound for arbitrary exponent factorizations

Use the [paired packet report, section 1](https://github.com/miracleyacchi-lab/open-math-research/commit/dd2163cb09bfd2f16aa511863fb2bcd537225c05) as a lemma, without assuming its conclusion solves finiteness. For an even unitary perfect number and any repeated odd prime q with exponent f=Gd, G a power of two, d odd, let Q_k=Phi_(2k)(q^G) for k|d. C_k includes all foreign repeated-base and binary factors from Q_k and its ordinary descendants. Write T=sum log2 C_k, N=tau(d). For a union with product Phi_(2l)(q^J), l odd, the report gives

    log2(J l/rad(l) · log2 q) ≤ h+log2(2h+12),   h=floor(log2 C),

where C is the product of its charges. All logs here are base 2. Set F(x)=x+log2(2x+12). For any divisor a|d partition indices k|d according to l=k/gcd(k,a). The product in a fiber equals Phi_(2l)(q^(Ga)): the roots of Phi_(2l)(X^a) have orders 2k with k/gcd(k,a)=l, and all are simple. The nonempty fibers correspond to l|d/a, so there are M=tau(d/a). Jensen's inequality for increasing concave F yields

    log2(G a log2 q) + sum_{r^u || d/a} u(u−1)/(2(u+1)) log2 r
       ≤ F(T/M).

Indeed each prime exponent j=0,...,u contributes max(j−1,0) to l/rad(l). This holds simultaneously for all a, including a=1 and d, with no restriction on the number of repeated primes. For a=r prime dividing d, M≥N/2, so log2 r ≤ F(2T/N). For a=1, u(u−1)/(2(u+1))≥u/6 when u≥2. Thus, writing s_1 for the number of primes occurring once in d,

    log2(f log2 q) ≤ 6 F(T/N) + s_1 F(2T/N).

For squarefree d with s≥1, directly choosing the largest prime gives log2(f log2 q) ≤ s F(2T/N), improving the previous 10s T/N whenever F(2T/N)<10T/N (in particular T/N≥1). This refines a necessary inequality. It provides no uniform upper bound for T/N. In the single-five case T=1+floor(X log2 5), and the central unsolved task remains an upper bound on X or another means of proving the required boundedness. No claim of a solution to [Erdős 1052](https://lefttosolve.com/p/Erdos1052.erdos_1052).

## Verification limits

Previous local scripts and saved outputs were compared byte for byte on a fresh run. No new Lean target is certified by this note. Its results are mathematical derivations and conditional consequences of the sources identified above. No formal solution or prize claim is made.
