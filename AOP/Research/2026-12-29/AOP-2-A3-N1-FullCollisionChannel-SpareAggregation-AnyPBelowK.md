# N1 spare aggregation sharpened: full-rank collision channels, any p<k, one orientation

30 December 2026 JST. This exact addendum strengthens `AOP-2-A3-N1-SpareBeta-ActualAllTargetLiteralAggregation-TwoOrientations.md`. It removes its p<=floor(P/2)-2 restriction and need for centered target/two source orientations. With EVERY source and target free FIRST, adjacent pivots, the spare aggregate theorem holds for ANY 1<=p<k, using only >D_agg distinct actual source rotations (same conservative rational-degree bound). The key is full injection of g at all source-free/target-pivot collision rotations, proved below for nonaligned and aligned cases. These remain rational-function tests ONLY, not actual physical source-target collisions.

## 1. Data already established and scope of improved lemma

N=1, P=k+1,L=P+2, source length ℓ0=2k+1,target ℓ1=2k+3. Actual groups disjoint contiguous roots r>ℓ0+ℓ1, free FIRST, all pivot pairs adjacent. Source rotates by a variable a, free s(a). At collision s=x with a target pivot, source extends forward, away from earlier target free f; no wrap back to it. Exactly one of two patterns:
- x is the FIRST pivot of its target pair: all source and target pivot pair EDGES are distinct (source pairing after x has opposite parity to later target pairing). They may share nodes, but no complete pair aligns.
- x is the SECOND pivot: every target pair AFTER that pair aligns with a source pair at collision, since source has k pairs after x and target total P=k+1. Earlier target pairs wholly disjoint from rotated source, target free f outside. Own pair contains source free x.
The ordinary g rational coefficient, its regularity in a at these collisions (including aligned cancellation), and own double extra-z pole coefficient J_x(β)=(F_hβ)_ownrow from the previous two-orientation lemma all apply unchanged. J_x is nonzero on V_s=ker η_s because its value on ℓ is nonzero by private f pole outside source. We improve only the rank of g(a0,z;β) at these fixed collision rotations: it is injective on FULL β∈C^P in both patterns. Thus on V_s rank k, enough for any p<k.

## 2. Near-zero moment/Taylor toolkit

Choose real distinct nonzero a_j, baseline poles ζ_j=ε a_j with ε→0 (notation ε here denotes pole degeneration, not physical Q perturbation). All block nodes nonzero. A raw pair function with nodes X,Y=Xω and common free s is 1/[(X-z)(Y-z)(s-z)]. After removing common (s-z)^-1 and fixed nonzero row constants, its degree d Taylor coefficient is X^{-d} times a common nonzero geometric factor Σ_{j=0}^d ω^{-j}, for d<=k<r. Thus for ANY q<=P such rows with distinct adjacent first pivots, the first q Taylor coefficients make an invertible weighted Vandermonde. Same for true target A_h functions: common (f-z)^-1 and pair constants harmless. This works even if free s equals one of the pair pivots in the rational collision test (still analytic near z=0).

Let Z_a(z)=∏(z-a_j). The source F_s Taylor normalization through degrees0..k−1 shows its cofactor kernel tends vector 1/Z_a'(a_j) up to scalar; normalized by ωℓ(0)=1, we have ℓ=O(ε^k), H_ℓ(X)→1, as previously proved. For ANY f(z) analytic near0 let I_s f be unique combination of true source row functions matching its first k Taylor coefficients. Then
    f^eval ℓ = O(ε^{2k}),
and f^eval E_s A_s(z) → I_s f(z).
First follows because I_s f^eval ℓ=0 and remainder evaluations O(ε^k), with ℓ=O(ε^k). For second, true source-row projection gives I_s f^eval E_s A_s=I_s f exactly. The right inverse E_s with ω_0 E_s=0 has norm O(ε^{-(k−1)}): normalize source Taylor rows through degree k−1 to their limiting powers of a_j, and scale added ω_0 row by ε^k, tending (1/Z_a'(a_j)); this last row is independent of lower powers because its contraction with their kernel is positive sum of real squares. The resulting square matrix invertible with bounded inverse; undoing the source row scales costs at most ε^{-(k−1)}. Thus remainder O(ε^k) times E_s →0. These limits hold coefficientwise in rational z formulas away from their actual physical poles.

If f corresponds to another adjacent pair with same free s and first pivot distinct from all source-pair first pivots (nonaligned case), f^eval ℓ has NONZERO leading ε^{2k} coefficient. Indeed first k+1 Taylor coefficient matrix of source rows and f invertible by the same Vandermonde, so f−I_s f has a nonzero k-th Taylor coefficient. Its contraction with normalized leading ℓ∼const ε^k/Z_a' has nonzero leading factor Σ a_j^k/Z_a'(a_j)=1. Consequently at nonaligned collision the raw cross row parameter γ_a=ξ_a P_a(s) is a valid independent coordinate via
    F_h β = diag(f_a^eval ℓ) γ,
where f_a is the target pair raw function with third node s. This relation is the true cross chart; even at s=x where ξ itself would diverge, γ is its regular rational collision coordinate.

For the true target row functions A_h,a(z), let C_h be their P-by-P Taylor coefficient matrix degrees0..k, invertible as above. Put L_h(w)=(C_h^-1 w)_k, the last Taylor-dual linear form on row vectors. Then
    ε^k F_h^-1 w → v_k L_h(w),
where v_k=(1/Z_a'(a_j)) is the last column of Vandermonde inverse. Indeed C_h^-1 F_h with rows scaled by ε^{-d} tends the square matrix (a_j^d). Thus for finite-limit vectors w,
    ε^{2k} ω_{F_h^-1 w}(0) → C L_h(w), C=Σ_j 1/(Z_a'(a_j))²>0,
    ε^{2k} Q_{F_h^-1 w}(z) → −C z^{L−1} L_h(w)
since the high moment term has extra ε^{L−1}. These are exact rational-function limits.

## 3. Full-rank g at NONALIGNED collision

Here all f_a have distinct pair edges from source pairs. Use γ coordinates above. For bounded γ, f_a^eval ℓ=O(ε^{2k}) and F_h^-1=O(ε^-k), so β=O(ε^k). Hence ωβ(d)=O(ε^d), H_β(X) tends a constant b(γ), linear in γ (bounded rational quantities have finite limits). H_ℓ→1. Write the exact ordinary derivative vector
    J_0(z)=F_h^-1 [ γ_a(f_a(z)−f_a^eval E_s A_s(z)) ]_a.
Its bracket tends γ_a [f_a(z)−I_s f_a(z)]. In the prior g formula the source correction term (ωβ0/ωℓ0) ω_{E_s A_s}(L−1) vanishes after multiplication by ε^{2k}, since ωβ0 bounded, E_s=O(ε^{-(k−1)}), and the high moment weights give an additional positive ε power. Therefore after scaling g by ε^{2k} and removing common nonzero rational scalar −C z^{L−1}, its limiting function is EXACTLY
    G_γ(z)= Σ_a w_a γ_a [f_a(z)−I_s f_a(z)] − b(γ) L_h(A_h(z)),
where w_a are coefficients of L_h.

All w_a nonzero, since the last Taylor dual is weighted Vandermonde dual. Moreover L_h(A_h(z)) has a GENUINE pole at target free f. Its residue is −Σ_a w_a, and this sum is nonzero as follows. Write F=1/f and X_a=1/x_a for the first pivot of each target pair, with y_a=x_a ω; the true A_h row constant at z=0 is
    C_a=f (X_a−F)(ω^-1 X_a−F).
Removing common Taylor factor (1−Fz)^-1 yields w_a C_a proportional to 1/Z_X'(X_a), Z_X(T)=∏_a(T−X_a) (geometric d=k factor common nonzero). Hence
    Σ_a w_a ∝ 1/Z_X(F) − 1/Z_X(ω F)
up to nonzero factors/sign, by partial fractions in (X−F)(ω^-1 X−F) and standard partial fraction identity Σ 1/[(X_a−u)Z_X'(X_a)]=−1/Z_X(u). Neither argument is a root, since target free FIRST means first pivots x_a=f ω^{2a−1} and r>ℓ1. Their ratio
    Z_X(ω F)/Z_X(F)
      = ∏_{j=1,3,...,2P−1} (ω−ω^{-j})/(1−ω^{-j})
has phase exp(iπP/r) times positive real: each factor equals exp(iπ/r) sin((j+1)π/r)/sin(jπ/r), all sine ratios positive. This phase is not 1 (0<P<r). Thus sum nonzero.

The source extends forward from x and f is outside, so neither any f_a raw (third node s=x) nor any I_s f_a source function has pole at f. If G_γ(z)=0 identically, the free-f pole forces b(γ)=0. Then Σ w_a γ_a f_a belongs to source row rational span. Multiply by (s−z). Each pair function becomes
    1/[(X-z)(Y-z)] = [1/(X-z)−1/(Y-z)]/(Y-X).
This is the edge incidence vector of its adjacent physical root pair in the fixed basis of simple node poles. The union of all source and target pair edges at this NONALIGNED collision has no duplicates and fewer than r edges, all in a single physical-root cycle. It is a forest (union of paths), so its edge incidence vectors independent (remove endpoints inductively). Therefore all w_a γ_a=0, hence γ=0. We have proved injectivity of the limiting rational linear family in all P γ coords. Choosing P generic evaluation z values gives a nonzero determinant of that limiting family; it persists after sufficiently small nonzero ε in the scaled actual g matrix. Thus actual g at this nonaligned collision is injective generically in baseline poles on physical β coordinates too, by the invertible γ chart. No claim of generic independent physical nodes: fixed roots and explicit forest were used.

## 4. Full-rank g at ALIGNED outward collision

Here own pair contains s=x (second pivot) and ALL later target pairs are aligned source pairs. Earlier D target pairs disjoint from rotated source; free f outside. In the removable aligned cross expression of the prior aggregation proof, numerator derivative has genuine double poles at that aligned pair's two pivots (moving pivot derivatives), with nonzero coefficients; subtraction D'^eval E_s A_s has only simple poles. Multiplying the normalized J_0 row and Q weighted target factor gives a genuine double pole in g at such a pivot, coefficient a nonzero scalar times (F_h β)_alignedrow. Other aligned rows have double poles only at their OWN pivots, source correction simple, target own subtraction simple; own pair has its separate double pole at source free x. Generic target weighted residue factors and Hℓ values nonzero exactly as before. Thus g identically zero forces (F_h β)_row=0 on every aligned row AND own row. There are q=P−D such constraints.

At earlier disjoint target pairs, simple residues again proportional to their actual linked literal c coefficients (no overlapping source terms), so these c vanish if g=0. At target free f, outside source and all raw cross rows, own subtraction gives residue proportional to Hβ(f^-1) with nonzero Q_{F_h^-1 1}(f) by the previous private pivot degeneration. Hence Hβ(f^-1)=0 and the D earlier pair necessary difference equations hold.

We verify that these constraints inject on the subspace F_A β=0, where F_A consists of the q aligned+own target rows, for generic baseline poles. If D=0, F_A=F_h invertible and done. Otherwise use ζ=ε a_j→0. In first P weighted moment coordinates ω_d=ωβ(d), d=0,...,k, the coefficient vector β has the exact expression
    β = Σ_{d=0}^k ε^{k-d} b_d ω_d,
where b_d uniquely satisfies Σ_j (b_d)_j a_j^e/Z_a'(a_j)=δ_{de} for 0<=e<=k. The b_d are evaluations at a_j of polynomials of degree k−d: choose monic degree k−d and successively fix lower coefficients to annul moments e>d, using Σ a_j^u/Z_a'=0 for u<k and =1 for u=k. For e<d conditions already vanish; e=d gives1. Thus the highest q moment columns b_k,...,b_{k-q+1} span polynomial evaluations degree<q.

By target adjacent-pair Taylor Vandermonde, row-normalized F_A tends the q-by-P ordinary powers (a_j^d),0<=d<q. Its matrix on these highest q b-columns is invertible in the limit: real distinct a_j, and a polynomial of degree<q orthogonal by unweighted sums to all monomials degrees<q must vanish (take conjugate coefficient combination and sum |poly(a_j)|²). Consequently F_A β=0 solves the high scaled coordinates ε^{k-d}ω_d (d=k−q+1..k) in terms of the lower coordinates, with inverse bounded near ε=0. All lower terms have powers ε^j with j>=q, so each high ω_d is O(ε^{q-(k-d)}) times bounded lower moments, hence tends zero. The lower D moment coords remain free. This gives an exact rational basis chart of ker F_A whose Hβ(X) tends arbitrary polynomial B(X) degree<=D−1 (higher ω at d>=P vanish by characteristic recurrence as usual). Simultaneously normalized Hℓ→1.

The D disjoint target pair equations and free equation therefore have limit
    B(f^-1)=0, Q(X)=B(X)(1−sX)/(1−fX),
    Q(X_a)=Q(ω^-1 X_a) for those D pairs.
Q polynomial degree<=D−1 and Q(1/s)=0. Its rotation difference degree<=D−1 has D distinct roots, hence zero, so Q constant=0. This is injective on the D-dimensional lower moment space, including D=1. The nonzero necessary-system minor persists at small nonzero ε, giving injection on actual ker F_A at generic baseline poles. Thus g full injective at the aligned outward collision too. The proof used f outside source, guaranteed by free-FIRST orientation.

## 5. Improved spare aggregation and rank consequence

We now have exact collision g injection on full β space P at EVERY target pivot collision in the free-FIRST source orientation. Restricting to true V_s=ker η (dim k) gives rank k. Its own private double-pole J_x is nonzero as before. Therefore for ANY p<k, generic p extra-pole evaluations on ker J_x inside V_s have full p rank (dimension k−1 and g injective), so common eval kernel contains β0 with J_x(β0)≠0. Analytic extension at collision valid since eval rank full and g regular (previous aligned cancellation proof). This yields genuine c_x rotation pole on that eval-kernel vector. Earlier target pivot rows regular at collision, free regular, possible later singular rows handled by BACKWARD induction from LAST pivot. The exact rational-minor degree argument of previous aggregation source (D_agg unchanged, no target-center assumption in degree count) now requires just >D_agg actual free-FIRST source rotations; annihilator λ would give rational row-span identity, use every own collision to kill all pivot λ, then free nonzero on spare kernel kills last coefficient. Thus arbitrary full target literal array aggregate from these many source spare β directions is proved for ANY 1<=p<k, one orientation.

In `AOP-2-A3-N1-AggregateSpareBeta-AllLiteralMixedRank-NoSlack.md`, replace target-center/two orientations by all free-FIRST and reserve only M0=D_agg+3 sources per inactive bin (one dedicated, >D_agg even after excluding last-active source). Replace its large-k gate by P_ch<k. All actual right rank, bin allocation, spare scaling, δ² role, ordinary-background and Schur steps unchanged. Therefore N1 expected-rank no-slack theorem holds within this weaker exact gate. At fixed compact aspect stratum it covers all critical ranks when k>P_ch, previous restrictive k>=2P_ch+3 unnecessary. Finite width/source reserve bounds, p_ch>=k, N1 integer seams and other stages remain. No universal min3 claim.
