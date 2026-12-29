# Full Loewner pole square for one large color, arbitrary number of small colors

Characteristic-zero symbolic proof, pending independent audit. Let k≥3,F≥2,t=Fk+1,h=t−k=(F−1)k+1. Then the actual full h-slot reverse-core Loewner–Gale pole at t is invertible. This covers arbitrary r0=k−1 with only F full-count units, including F fixed and k unbounded (e.g. F=3, residue k+2 about half h). It uses nonconstant z in the sole large p color and a controlled ordered degeneration on small-color scalars. It does not assert all partial widths at this t without separate proof.

## 1. Exact coordinate blocks and nonconstant z

In the full dual map of the earlier Loewner–Gale correspondence let p_m=e_L for the sole large color L of n=F+1 labels, and p_j=e_S for the k−1 small colors S each F labels. Let ζ_L,ζ_S be a circuit in C^{k−1} with sum0, all small ζ_S a basis. In each small color put z_j=ζ_S. For large label m put

 z_m=ζ_L+η a_m Σ_{S small} γ_S ζ_S,

with γ_S distinct fixed nonzero scalars, η an auxiliary parameter, all a labels distinct nonzero. We will enforce both Gale moment equations by exact nonzero row scales at the end; rank unaffected by such scales. Set all λ_j in small color S to λ0+δ ν_S (ν_S distinct). Large λ_m distinct and different from λ0. E_mj=(λ_m−λ_j)/(a_m−a_j) symmetric, denominator never zero. λ repetitions in each small group legal for this auxiliary dual proof; final distinct λ perturb follows from a nonzero rank minor.

Write C_S for the F×(F+1) matrix rows s∈S and columns m∈L, entries E_ms. At δ=0 it is weighted Cauchy (λ_m−λ0)/(a_m−a_s), so full row rank and its kernel one-dimensional with every coordinate nonzero. Choose normalized rational right kernel k_S(δ) converging to explicit k_S below. For S≠T small colors the square matrix from S sources to T targets (rows index S, cols T for notation) is δ(ν_S−ν_T) H_ST with H_ST entries 1/(a_s−a_t), exact invertible finite δ and ν distinct.

At coordinate p, source L equations decompose by small ζ_S basis; its kernel consists of one scalar per S, with source vector component k_S(δ). For source small S, use z basis excluding ζ_S. At target L the ζ_L coefficient of z_m is 1−η γ_S a_m, and the coefficient of other small ζ_T is η(γ_T−γ_S)a_m. The map has full column rank: for its ζ_L source component the (F+1) target L rows give C_S^T scaled by nonzero entries, injective; given that component, remaining small target blocks T≠S are invertible square, forcing all source components zero if outputs zero. Thus coker at S one-dimensional, represented by covector whose large-target coordinates are

 α_L=diag(1−η γ_S a_m)^(-1) k_S(δ),

and whose target T≠S small coordinates solve exactly

 α_T= −η(γ_T−γ_S)/[δ(ν_S−ν_T)] · H_ST^(-1) C_S diag(a_m) α_L.

This follows by enforcing each dual source functional ζ_T in the coker equation, with no other contributions. All required denominators nonzero at finite small η,δ. Thus initial full dual square has kernel and coker each dimension k−1, and no hidden residual.

## 2. Actual first-order p motion and its residue

Move large label m physically in p-space by ε Σ_S c_m^S e_S, leaving small p and all z fixed. At a target j in L, represent its quotient by subtracting its own moved p_j, so S-coordinate from another large p_m is ε(c_m^S−c_j^S). At target T small≠S, the S coordinate is direct ε c_m^S, and at target S it is removed by own quotient. For domain kernel component T, large target j has z_j·u_m=(-1+η γ_T a_j) k_T(m); small target group T has component k_T and any other small target zero.

Consequently induced first-order residual from kernel T to coker S is exactly

 B_ST = α_L^T diag(-1+η γ_T a_j) C(c^S) k_T + 1_{T≠S} α_T^T C_T diag(c^S) k_T,

where C(c)_{jm}=E_mj(c_m−c_j), zero own diagonal. C(c) skew. In particular B_SS=−k_S^T C(c^S)k_S=0 exactly. For fixed finite η, scale by δ/η and send δ→0: first term disappears, second has precisely the above Cauchy inverse pole. Then η→0 gives off-diagonal limit

 M_ST= −(γ_T−γ_S)/(ν_S−ν_T) · K_ST,
 K_ST= (C_S diag(a) k_S)^T H_ST^(-T) (C_T diag(c^S) k_T),

all C,k here evaluated at δ=0. This is an actual sequential leading coefficient, not simultaneous incompatible target poles. We now construct its invertibility.

## 3. Exact Cauchy interpolation calculation

Let V_L(x)=∏_{m∈L}(x−a_m), V_S(x)=∏_{s∈S}(x−a_s), monic degrees F+1,F. Put σ_S=sum a_s, τ_S=second elementary symmetric coefficient of the roots in S, and σ_L=sum large a. At δ=0 choose

 k_S(m)=V_S(a_m)/[(λ_m−λ0) V_L'(a_m)].

This is nonzero each coordinate and in kernel by partial fraction identity

 Σ_m [(λ_m−λ0) k_S(m)]/(x−a_m)=V_S(x)/V_L(x).

Asymptotic gives Σ_m(λ_m−λ0)k_S(m)=1 and Σ_m a_m(λ_m−λ0)k_S(m)=σ_L−σ_S. Therefore C_S diag(a)k_S is the F-vector all ones (multiply a_m/(a_m−a_s) identity), and C_T diag(a²) k_T at target t is a_t+σ_L−σ_T. For fixed S,T, α=H_ST^(-T) w (w target values) means rational function G(x)=Σ_{s∈S}α_s/(a_s−x) interpolates w at all a_t, t∈T. It is unique proper rational with those poles because Cauchy invertible. Its leading asymptotic is −(Σα_s)/x. For w=ones, G=1−V_T/V_S, so Σα_s=σ_S−σ_T. Thus for c^S_m=a_m, K_ST=σ_S−σ_T. When σ_S=σ_T, take c^S_m=a_m² so w(x)=x+σ_L−σ_T. Now G=(x+σ_L−σ_T)(1−V_T/V_S) is proper since equal sums and matches all w, and its 1/x coefficient is −(τ_T−τ_S). Hence K_ST=τ_T−τ_S. These are exact identities, including signs, no generic coefficient assertion.

## 4. Full small-color matrix by pair/triple scalar clusters

Partition small colors into disjoint pairs if even number k−1, or pairs plus one triple if odd. Choose their actual root sets (all a distinct nonzero). In each pair choose σ_S≠σ_T. In a triple label S,T,U, choose σ_S=σ_T, τ_S≠τ_T, and σ_U different. These are possible with F≥2: choose two distinct F-element sets with same prescribed sum and different second elementary symmetric (nonconstant polynomial on the fixed-sum hyperplane), avoid all previously chosen finitely many roots and zero; choose third with different sum. For remaining colors freely distinct sums within each pair. Choose all c^S_m=a_m except for the first color S of the triple use c^S_m=a_m².

Now give ν_S distinct values within each small-color package tending to the same PACKAGE mean with different slopes as parameter ω→0, and package means distinct nonzero. Multiplying M by ω makes its leading matrix direct sum of package blocks. Each within-package scalar factor (γ_T−γ_S)/(ν_S−ν_T) has nonzero residue symmetric in S,T; each cross-package vanishes. A pair's zero-diagonal 2×2 block invertible because K_ST and K_TS both nonzero. Triple's determinant of zero-diagonal 3×3 is the sum of the two orientation products; one orientation S→T→U→S has all nonzero by §3, and the other contains K_TS=0 because sums equal and c^T=a. Thus triple determinant nonzero exactly, including all scalar factors. Choose finite distinct ν preserving full rank of M. Then finite nonzero η sufficiently small preserving its leading determinant, then finite nonzero δ sufficiently small preserving the scaled B determinant. More explicitly for this fixed η the δ→0 residue of δB/η is regular and its limit as η→0 is M; choose η first from that open and δ second. Now the actual first-order p-motion residual B full rank, and exact Schur complement of the initial invertible rank block gives full dual determinant at genuine finite nonzero ε. No competing limits used simultaneously.

## 5. Exact Gale moments and physical witness

At this finite tuple scale every z_j by nonzero weight. Each output block is multiplied by its own weight, so full dual rank unchanged. Choose large-label weights w_m generic nonzero. In the small ζ_S coordinate, the large contribution is w_m(−1+η γ_S a_m). Choose weights of the F small labels in S to solve the two moment equations with these large sums on the opposite side (sum and a-weighted sum). Distinct a in S implies solvability. For F≥3 each coordinate of small solution can vary using a three-label kernel relation, hence choose all nonzero. For F=2 the unique two weights are linear functions of large weights, neither identically zero: each coefficient contains (1−η γ_S a_m) times the difference of a_m and the other small root, both nonzero. Thus choose common generic large w avoiding all zero conditions, then all nonzero small weights (works equally for F>2). This imposes Σ z=Σ a z=0 exactly because small ζ basis. Z full rank from small colors. Perturb λ_j individually to distinct values preserving full dual rational determinant (Gale moments independent of λ); choose p generic if needed (full determinant open) so all rank/frame conditions hold. Construct Y normalized with first rows1,a as annihilator of Z, and B basis of ker P^T; exact full duality gives actual h-slot Loewner reverse-core square. Return to finite scalar ζ,C and physical A-motion using previously verified core proof. All marks genuine, no protected/conditional extra assumption. Arbitrary h-tail extension then applies.

## 6. Adjacent-layer and arbitrary factor-count consequence (e=0 on both ranks)

At this h,t core S0=2h+k+2. Choose nonnegative integer m≡−k−1 mod (h−1), and add m h actual chart variables in arbitrary tail types. Then S=S0+m h has residue k+2 modulo h and residue 3 modulo h−1 (since h≡1). At h′=h−1 use the independently established complete scalar cluster t′=h′+1=h core (k′=1), so full square proven with S0′≡3, and S−S0′ a nonnegative multiple of h′ for large m. Both cores fit any base with at least three chosen actual factors of vector dimensions at least h+k+2,h+1,2, the rest arbitrary allowed factors; distribute added chart variables arbitrarily (tail types preserved). For any fixed number of base factors ≥3, take m in this progression arbitrarily large, distributing chart variables among three chosen factors so their dimensions grow proportionally to S (and leave any additional factors fixed ≥2). Then base product N grows at least order S³. This ensures a complete-format family for every tensor order ≥4, without needing arbitrary partial widths in these large-residue cores.

Indeed r=N−S−h, and critical floor rank equals r whenever integer last dimension d lies in half-open interval [rS/(S+h), S(r+1)/(S+h−1)). Its exact length is S N/[(S+h−1)(S+h)], tends to infinity at order S², hence exceeds h(h−1); also every such d for sufficiently large m exceeds all base dimensions and is less than r (asymptotically N≫S). Choose d≡r+h mod h(h−1) inside the interval. Then ℓ=r−d divisible by h and ℓ+1 divisible by h−1. At rank r, and adjacent rank r+1=N−S−(h−1), the full weighted square plus ordinary grouping (e=0, previously proved) establishes expected tangent rank on actual respective room signs. If lower room exactly zero it already fills; otherwise r+1 is the critical ceiling and upper fills. All ranks follow by tangent monotonicity. This is a genuine infinite all-secant family in arbitrary tensor order with precisely specified dimensions and rank congruence; it does NOT claim every d or every h,k residual or arbitrary partial e at the g=1 core. No novelty priority or Lean claim.
