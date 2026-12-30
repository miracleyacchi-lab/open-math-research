# Cyclic generic polynomial convolution: exact structural rank and balanced mixed-seam saturation

30 December 2026 JST. Addendum to `AOP-2-A3-StructuredMixedSeam-WeightedCycleResolvent-PolynomialConvolution.md` and its positive eigenrow convention clarification. This proves the unrestricted right-residue multiplexing rank under the stated independent-left-channel gate. The baseline actual literal-diagonal restrictions are NOT handled by this lemma.

## 1. A cyclic interval convolution determinant lemma

Let R,m,H,p be positive integers with p<=R. Fix a set J of selected positions in Z/RZ, identified with integers 0,...,R-1, and a nonzero scalar q0. Let P_d (0<=d<p) be H-by-m matrices of independent variables. Consider the polynomial multiplication map

    (⊕_{j∈J} C^m τ^j) -> (⊕_{t=0}^{R-1} C^H τ^t),
    g -> (Σ_{d=0}^{p-1} P_d τ^d) g mod (τ^R-q0).

Its entry from source (j,i) to target (t,h) is zero unless d=(t-j) mod R lies in [0,p-1]. In the nonzero case the entry is the independent variable (P_d)_{h,i} times 1 or q0 according as j+d<R or >=R. The zero pattern is a cyclic forward interval graph, with m source copies and H target copies per position.

**Claim:** every square submatrix admitting a perfect matching in this nonzero pattern has a nonzero determinant polynomial. Consequently the generic rank is precisely the graph's maximum matching size.

Proof. Give each source (j,i) its lifted coordinate x=j+φ_i and each target (t,h) its coordinate y=t+θ_h, with all rational offsets distinct within each family and

    0 < φ_i < θ_h < 1/3

for every i,h. Their ordering within one site is fixed and all lifted coordinates in one period are distinct. An allowed edge has a unique target lift y+νR (ν=0 or 1) so that its displacement is

    Δ = d+θ_h-φ_i,   0 < Δ < p-1+1/3.

Extend any matching on the chosen square submatrix periodically on the real line by period R. Among the finitely many matchings choose one minimizing ΣΔ² on a period.

This minimizing periodic matching is noncrossing. Indeed if x1<x2 but their matched target lifts Y1>Y2, exchange the two target lifts, together with all periodic translates of these two edges. Distinct source labels and distinct target labels are involved: two copies of a single source or a single matched target would already be ordered. The new displacements Y2−x1 and Y1−x2 lie strictly between the smaller and the larger original displacements, hence in (0,p−1+1/3). Their fractional parts still equal some θ_h−φ_i in (0,1/3), so their integer parts remain in [0,p−1]; the exchanged edges are allowed. After choosing the target lifts relative to source lifts in the reference period, the same swap is a genuine matching of the reference square submatrix. Its cost decreases strictly:

    (Y1−x1)^2+(Y2−x2)^2−(Y2−x1)^2−(Y1−x2)^2
       = 2(x2−x1)(Y1−Y2)>0.

This contradicts minimality. Thus sources and their actual lifted targets are strictly order-preserving.

To see uniqueness at fixed winding, extend the sorted source and target coordinate lists of size n periodically, as x_{i+n}=x_i+R and y_{i+n}=y_i+R. Any order-preserving periodic bijection is the single index translation x_i -> y_{i+k}. The sum over a period of the selected integer shift indices d differs from the sum of base target positions minus base source positions by R times the total wrap count. Equivalently, the sum of lifted target coordinates for index translation k increases by exactly R when k increases by one. Hence the sum Σd fixes k uniquely. If another determinant term has the same monomial in the variables (P_d)_{h,i}, it has exactly the same multiset of (h,i,d), so the same cost and the same Σd. It too would be minimizing and order-preserving, with that same k. It is therefore the identical matching. The chosen term occurs only once, and its coefficient is a sign times q0 to a nonnegative integer power, never zero. This proves the claim. Absence of larger matchings gives the opposite upper bound by the determinant expansion. The argument includes p=1, a single-row submatrix, and any nonzero wrap scalar.

## 2. Exact maximum rank for mechanically balanced J

Assume 1<=s0<=R and choose

    J={floor(jR/s0): 0<=j<s0}.

Every cyclic interval of ℓ consecutive gaps between selected starts has length either floor(ℓR/s0) or ceil(ℓR/s0), including wrap. If

    p>=ceil(R/s0)+1

(and p<=R), then for every subset I⊆J, its forward interval neighborhood N(I)=∪_{j∈I}{j,j+1,...,j+p-1} mod R satisfies

    |N(I)| >= (R/s0)|I|.

If N(I) is all sites this is immediate. Otherwise cut the circle at a site outside N(I), and decompose the union into disjoint contiguous components. A component with ℓ selected starts in their cyclic order includes an integer interval from the first start through the last start plus p−1. Since ℓ selected starts are at least ℓ−1 gaps apart in the full selected sequence, the interval length is at least floor((ℓ−1)R/s0)+p >= ceil(ℓR/s0). Summing proves the inequality. Empty subset is trivial.

If m s0<=H R, every subset of individual source copies occupies some I and has at most m|I| copies, whereas its full neighbor copies are H|N(I)|>=H(R/s0)|I|>=m|I|. Hall gives a matching covering ALL source copies. If m s0>=H R, consider any subset of target copies, occupying sites T. Let I be the selected source starts with no neighbor in T. Then |T|<=R−|N(I)| <=(R/s0)(s0−|I|). Its neighbor source copies count m(s0−|I|)>=H|T|, which bounds its number of copies. Hall gives a matching covering ALL target copies. Section 1 yields exact rank

    min(m s0, H R).

If p=R, every site is adjacent to every selected start, so this conclusion also holds even when ceil(R/s0)+1>R (in particular s0=1). Therefore sufficient general p is min(R, ceil(R/s0)+1). No assertion that smaller p always works.

## 3. Consumption by the actual a=3 mixed Fourier rank

Use the notation of the preceding weighted-cycle note. k=floor(s/R) base evaluation channels, with residual selected long segment indices J, |J|=s0; choose mechanical J as above, which prescribes the cyclic order of the shorter and longer short segments. Actual long start gaps become G0 and G1=G0+D0, as required. Independent left base evaluations consume disjoint km output coordinates. The remaining left output dimension is H=H0, input dimension m per selected segment.

Take p=min(R,ceil(R/s0)+1) further poles with p<=D0. At the right-specialization ξ_l^{D0}=q (same generic q nonzero), their u_l=ξ_l^{G0} are distinct since gcd(G0,D0)=1. Choose q to avoid finitely many forbidden denominators and all physical/baseline roots and base-evaluation inverses. The weighted shift resolvents have the common cyclic eigenbasis (positive eigenrow convention), and clearing the common reciprocal denominator gives an arbitrary H-by-m matrix polynomial of degree<=p−1, since the p scalar reciprocal numerators form a basis and their left coefficient matrices are arbitrary. Wrap scalar q0=q^{s0} is nonzero. Thus the preceding matching proof applies exactly. The rank on unrestricted residual components is min(m s0,H0 R).

Actual left freedom had been proved for GENERIC joint pole choices, not necessarily on the common-q closed locus. We do not require generic-left dominance on that special locus. The structured right specialization with arbitrary left matrices produces a nonzero minor, which persists on an open neighborhood in the full independent pole/left parameter product. Choose generic finite poles from the nonempty left-freedom open there (equivalently, intersect the nonzero right-minor locus and the generic-left-lift locus in the irreducible full parameter product). Then realize its desired left matrices by the actual pure β directions from the previous private-pole/matroid lemma. No denominator is zero, and no singular pole is used in the actual witness.

The available independent-left channels must satisfy the earlier literal-kernel freedom budget z>=m(s1+k+p), including the k base and p new channels. The source/target baseline literal restrictions are still not included in the unrestricted-domain rank computation. This is a genuine resolution of the right mixed-block convolution problem within that gate, not a full AOP rank proof.
