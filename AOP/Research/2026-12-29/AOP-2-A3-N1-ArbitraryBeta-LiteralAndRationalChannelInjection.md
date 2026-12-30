# N=1 arbitrary-β literal and rational Q-channel injections

30 December 2026 JST. Exact structural theorem for the actual arbitrary ordinary β cross channel of `AOP-2-A3-N1-OrdinaryBeta-ActualQDerivative-OverlapCancellation.md`. It proves injectivity of its linked literal map and its scalar rational extra-pole response, hence independent evaluation freedom on the true W-preserving β subspace for p<=k per pair. It does NOT establish simultaneous inactive-bin target literal rank across multiple sources; full N1 proof remains open.

## 1. Data and literal coefficient injection

Fix any disjoint actual contiguous physical source short group and target long group, each free-first and adjacent pivot pairs, with distinct r-th root labels. N=1, P=k+1, L=P+2. Source F_s matrix k-by-P, kernel line ℓ; actual target cross pole vector β∈C^P arbitrary (true pivot coefficient chart). The short retained polynomial is
    H_w(X)=Σ_{d=0}^{P+1} ω_w(d) X^d,
    ω_w(d)=Σ_j w_j ζ_j^d/Z'(ζ_j).
At source free s, target free f and target pivot pair x,y, vanishing of both linked literal diagonal entries for β gives (using exact actual cross scalar ξ from earlier mixed source)
    ξ(s−y) H_ℓ(x^-1)=(f−y) H_β(x^-1),
    ξ(s−x) H_ℓ(y^-1)=(f−x) H_β(y^-1).
At target free f, coefficient is −α_β(f), so zero gives H_β(f^-1)=0. Divide only by nonzero prior H_ℓ values, or cross-multiply. Eliminating ξ yields the NECESSARY linear constraints on β:
    H_β(f^-1)=0;
    (s−x)(f−y) H_β(x^-1) H_ℓ(y^-1)
       =(s−y)(f−x) H_β(y^-1) H_ℓ(x^-1)
for every target pair. We prove these constraints alone injective on generic baseline poles (fixed physical roots).

Choose baseline poles ζ_j=ε a_j, with a_j distinct real nonzero constants, ε→0. Source row rational function A_s(z) for its pair X,Y=Xω (or swap labeling) is a nonzero row constant times 1/[(X−z)(Y−z)(s−z)], where ω primitive r-th root. Its first k Taylor columns in z are independent across source rows: after removing the common invertible Taylor factor 1/(s−z), coefficient of degree d of 1/[(X−z)(Y−z)] equals row scalar (XY)^−1 times X^{-d} Σ_{j=0}^d ω^{-j}; each geometric factor nonzero since d+1<=k<r. Thus k-square weighted Vandermonde invertible. For ε small, invertible row operations and row powers ε^{-d} put F_s into a chart tending the k-by-P powers (a_j^d), d=0,...,k−1. Its normalized cofactor kernel tends ℓ_j^0=1/Z_a'(a_j) (up to common scalar), with Z_a(X)=∏(X−a_j).

Z'(ζ_j)=ε^{P−1} Z_a'(a_j). For a kernel representative tending ℓ^0, the sum for ω_ℓ(0) times ε^{P−1} tends Σ_j 1/(Z_a'(a_j))²>0 (real constants). Thus normalize ℓ by ω_ℓ(0): all ω_ℓ(d) for d>=1 tend zero (ε^d times bounded quotient), and H_ℓ tends constant 1. This normalization is legal at sufficiently small nonzero ε. For arbitrary β, its first P moments (d=0,...,P−1) are invertible linear coordinates by weighted Vandermonde at distinct poles. Its higher d=P,P+1 moments are linear combinations of these by characteristic recurrence of roots ζ_j, with coefficients tending zero as ε→0. Hence in these coordinates H_β tends arbitrary polynomial B(X) of degree<=P−1.

In the limiting necessary equations, B(f^-1)=0, so
    Q(X)=B(X)(1−s X)/(1−f X)
is an actual polynomial of degree<=P−1 (and Q(1/s)=0). The pivot relations reduce exactly to Q(x^-1)=Q(y^-1) for each pair. Since each pair consists of adjacent labels, after orienting first/second, y=xω. The polynomial Q(X)−Q(ω^-1 X) has degree<=P−1 and at least P distinct roots x^-1, hence identically zero. As 1−ω^{-d}≠0 for 1<=d<=P−1, Q is constant. Q(1/s)=0 implies Q=0 and B=0. Thus the limiting necessary coefficient system on the first P moments is injective. Its nonzero maximal minor persists at small generic nonzero ε, and hence on a nonempty generic baseline-pole open. All earlier denominators and actual coefficient rank conditions intersect this open (no simultaneous special degeneration asserted). Therefore the true literal coefficient map β↦c(β)∈C^{2k+3} is injective for fixed actual groups. Finite intersection works across all actual source-target pairs.

## 2. Rational ordinary Q channel injection by target residues

Use the exact g^{ord}_{Hs}(z;β) formula from the previous ordinary derivative note, with Q_w(z)=ω_w(L−1)−z^{L−1}ω_w(0), E_s and M as there. At a target pivot x in pair x,y, the only terms with a pole at x arise from cross A_hs(z) in row a and own A_h(z) in same row a; source A_s regular (groups disjoint), all other target rows regular. The residue is a nonzero common geometric factor times
    Q_{F_h^-1 e_a}(x)
      [ ξ(s−y) H_ℓ(x^-1) − (f−y) H_β(x^-1) ].
The bracket is exactly the linked literal coefficient at that pivot after dropping its known nonzero row scalar. The weighted factor Q_{F_h^-1 e_a}(x) nonzero generic by earlier private-target-pivot degeneration (choose baseline pole tending to the other adjacent pivot y, others to their private distinct pivots, leading row-scaled diagonal F_h). Thus identically zero rational g implies BOTH pivot literals zero in every pair.

At target free f, cross A_hs regular (its third node is source free s), source A_s regular. Own A_h(z) has residue −1 in EVERY row because P_a(f)=(f−x)(f−y) cancels the other two denominators at f. Hence rational g residue at f is a sign times
    H_β(f^-1) Q_{F_h^-1 1}(f).
The latter weighted factor nonzero generically. Bring each of the P baseline poles near a private pivot of its target pair. Choose the first pair's pivot immediately adjacent to f (whose (L−1)-st power differs from f's since r>L−1) with distance of order ε; choose all other private-pivot distances of order ε². Row-scaled F_h tends an invertible diagonal, so F_h^-1 1 has selected first coordinate leading nonzero order ε, all other coordinates o(ε) (inverse offdiagonal corrections are o(ε), and other row scales ε²). In Q coefficient sum Σ_j (F_h^-1 1)_j (ζ_j^{L−1}−f^{L−1})/Z'(ζ_j), the first leading coefficient is nonzero; limits of private pivots distinct. This proves the stated nonempty pole open and allows finite intersection with all previous opens.

Therefore g(z;β) identically zero implies every target pivot AND free linked literal coefficient zero. By §1, β=0. The ordinary derivative coefficient map from β to actual rational functions of extra pole is injective. The formula defining this scalar coefficient was derived after summing and canceling the ordinary η q'_0 term via Π. In particular it is valid for an individual pure/W-preserving direction (η=0), where no ordinary column constraint issue arises.

## 3. Exact evaluation consequence on the W-preserving β space

The subspace V_s={β:η_s(β)=0} has dimension P−1=k. This is the true general W-preserving direction space, not merely the one-dimensional pure line span ℓ_s. Since the rational response g is linear and injective on it, for p<=k distinct generic extra poles ξ_l the coefficient map
    V_s → C^p,  β↦(g(ξ_l;β))_l
has full row rank p by the standard greedy evaluation of independent rational functions. Common generic poles can serve all finitely many pairs. When p<k, each individual linked target literal scalar functional that is nonzero on V_s is nonzero also on the kernel of these p evaluations at generic poles: its own kernel in V_s has dimension k−1>=p, and g restricted there injective, so p evals already surject on that hyperplane; rank increment for adding the scalar functional is one. All individual literal functionals are indeed nonzero on V_s because they are nonzero on the pure ℓ_s by earlier exact fixed-root pure-pair lemma.

This supplies per-pair arbitrary p extra-Q coefficients even at N1 source scarcity when k sufficiently large, and one can vary any SINGLE target label scalar on the same W-eval kernel for p<k. No simultaneous ℓ1-array freedom asserted: the remaining per-pair dimension k−p may be small, and aggregating across source rotations with tied source roles requires further exact rank argument. Ordinary η image and all actual literal constraints remain mandatory.
