# Reverse projected core: incomplete extra clusters of size h and h−1

Symbolic characteristic-zero proof, pending independent audit. Reduces core width for two useful residues beyond the requirement that every extra scalar cluster have h+1 labels. Uses the previously established actual reverse-core first-order repair, common-C quotient and fiber elimination (AOP-Symbolic-Arbitrary-Residue-Mixed-Square-Reverse-Core.md). No general arbitrary residue partial proof is inferred. Main result: a full h-slot square for t=h−1 (h≥4, residue S0≡1 mod h) or t=h (h≥2, residue S0≡2 mod h), optionally plus any number of complete clusters of size h+1. Arbitrary later h-tail singular extension applies. These t require only width A=t+2 and width B=h+1.

## 1. Leading pole and regular Schur complement for one incomplete cluster

Use exactly the audited reverse-core chart: two full A slices with common normalized wide B coordinate basis x_r (r=0,...,h), binary C directions coalescing to distinct constants C0,C1 for algebraic evaluation, t extra A-pair slices. Core relation rows both copies of e_r for r=1..h and starred row −allones. Extra rows b^m∈C^h, extended by b_0^m=0. After normalized target quotients and scalar-fiber elimination, the remaining relation-parameter map θ_l∈C^h from each extra label l follows the exact formula in that proof. Let this incomplete cluster consist of g extra labels, g=h or h−1, and let scalar products s_l→σ with distinct first-order slopes, σ avoiding all core scalar products. Keep their B vectors y_l fixed in common x_r coordinates, normalized Σ_r y_l,r=1; choose them independent, so Y=span{y_l:l in cluster} dim g. Their binary C_l varies to attain s_l (B_1(y_l) nonzero); choose limiting C_l distinct and away from C0,C1.

Choose b rows such that any g−1 within the cluster independent. The within-cluster leading pole from extra source l to target m≠l is nonzero scalar (b^m·θ_l)[y_l] modulo y_m, exactly the earlier formula. At each target, the g−1 foreign vectors independent because all y_l independent. Thus leading pole rank g(g−1), with kernel for source l

K_l={θ∈C^h : b^m·θ=0 for all other cluster members m},

dimension h−g+1. The corresponding target cokernel of the leading pole block for target m is C^{h+1}/Y, same dimension h+1−g. Any added complete cluster size h+1 has invertible leading block as proved earlier; cross-cluster edges are regular because distinct scalar means.

The leading-pole matrix on each cluster is independent of regular core terms. After isolating an invertible maximal leading-pole minor, the residual Schur coefficient at order zero on its kernel→cokernel is exactly the regular map below (inverse of leading block order ζ, all off-cluster terms regular). For the incomplete cluster, projecting every target further modulo the entire fixed Y kills ALL contributions proportional to y_l, including offdiag extra-label terms at every ζ (even their pole/regular parts). Fiber variables were already eliminated; no hidden basis variation in this residual quotient because Y fixed. Therefore the sole surviving core contribution from θ_l∈K_l to target m is, up to sign,

π D_{b^m}(y_l) · [ (C_l−C0)/(C_m−C0) F_l^0(θ_l) − (C_l−C1)/(C_m−C1) F_l^1(θ_l) ],

where π:C^{h+1}→C^{h+1}/Y, D_{b^m} denotes coordinatewise multiplication by the extended b^m row, and
F_l^i(θ)=Σ_{r=1}^h θ_r[1/(a_r C_{1−i}−s_l)−1/(a_0 C_{1−i}−s_l)].
This follows by taking the previously established normalized slice-difference formula: the foreign core part at row r is y_{l,r} times a scalar G (independent of r, killed as y_l∈Y) minus y_{l,r} b_r^m F, and the other extra term is also proportional to y_l. At the limit s_l=σ within the incomplete cluster, all F forms evaluated there. No need to assume nonzero other regular edge minors.

Thus setting scalar coordinates X_l=(C_l−C0)F_l^0(θ_l), Z_l=(C_l−C1)F_l^1(θ_l) yields residual map at target m
π D_{b^m}( X/(C_m−C0) − Z/(C_m−C1) ),
where X=Σ_l X_l y_l and Z=Σ_l Z_l y_l in Y. It remains to make this actual residual map invertible on the specified relation kernel dimensions (one or two per source).

## 2. Incomplete cluster size g=h

Choose b^l=e_l for l=1,...,h, extended b_0^l=0. Then K_l=span(e_l). Let y_l=(e_l+e_0)/2 in the common normalized B-coordinate basis (sum of coefficients1). These h vectors independent, Y codim1, every π(e_l)≠0 since π(e_l)=−π(e_0) and e_0∉Y. The pure B coordinates a_l can be chosen distinct nonzero, so actual scalar means σ give C_l=σ/( (a_l+a_0)/2 ) distinct and nonzero, avoiding C0,C1 and corresponding core products generically.

For m≠l, D_{b^m} y_l=0; for m=l, equals e_m/2. Thus residual map is diagonal on θ_l∈span e_l, its diagonal coefficient proportional to (F_l^0−F_l^1)(e_l), which is nonzero generically (distinct C0,C1 and independently variable a_l,a_0; e.g. tune a_l near σ/C1 only, avoiding other pole). The quotient [e_m] nonzero. Hence residual full. Along with leading poles, the incomplete size h cluster gives maximal full square. This is consistent with the already-known residue2 but permits this narrower alternative core arrangement.

## 3. Incomplete cluster size g=h−1, h≥4

Here h=g+1, target quotient R=C^{g+2}/Y dimension2. Choose b^m=e_m+e_{m+1} on the first g ordinary coordinates, cyclically for m=1,...,g (e_{g+1} here means e_1 in the cycle; the unused actual h-th coordinate stays0). For g≥3 any g−1 rows independent: if g odd the cyclic I+shift matrix is invertible; if g even its only relation up to scale is the full alternating sum, so deleting any row removes all dependence. This follows directly from coefficients c_m+c_{m−1}=0 around the cycle. Thus every source K_l has dimension2.

Choose the g-dimensional Y generically in C^{g+2} such that the first g ordinary coordinate evaluations ℓ_1,...,ℓ_g form a basis of Y^*, and each two consecutive projected coordinate vectors π(e_m),π(e_{m+1}) independent in R. These are nonempty simultaneous conditions: realize Y as graph over the first g coordinates with two extra-coordinate components, choosing the g graph columns in C² pairwise nonproportional, so the projected coordinate vectors are their negatives (in quotient basis). Pick normalized y_l forming a basis of Y, possible on dense affine chart because Y not contained in the normalization hyperplane. Choose actual B scalar coordinate data a_r distinct nonzero, with a·y_l distinct nonzero; then the limiting C_l=σ/(a·y_l) are distinct nonzero, avoiding C0,C1 and core scalar coincidences on generic parameter choices.

For each source l, the two forms F_l^0,F_l^1 restrict independently to K_l for a nonempty open of the common core scalar data a_r,C0,C1,σ. Indeed find two coordinate restrictions r,s independent on its fixed 2D K_l. Let a_r approach σ/C1 and a_s approach σ/C0, keeping C0≠C1,σ nonzero so these two values different, all other a finite away. Then suitably scaled F_l^0 tends to nonzero multiple coordinate r, F_l^1 to coordinate s, proving their restricted two-row determinant nonzero rationally. Actual valid scalars choose away from all poles. This argument for each l gives a nonempty open on the same free scalar parameter space; intersect all of them and the extra-point normalization/scalar-distinction opens. No common pole specialization is needed. Thus X_l,Z_l independently arbitrary scalar coordinates of θ_l, and X,Z range over all Y×Y.

At target m, b^m has precisely the two chosen cycle coordinate supports with nonzero coefficients. Hence vanishing of residual map is equivalent, because π(e_m),π(e_{m+1}) independent, to

ℓ_m(X)=λ_m ℓ_m(Z),  ℓ_{m+1}(X)=λ_m ℓ_{m+1}(Z),
where λ_m=(C_m−C0)/(C_m−C1) are pairwise distinct. Each of the g coordinate forms appears at its two incident consecutive cycle edges with DIFFERENT λ values. Therefore its evaluations on both X,Z must vanish. Since ℓ_1,...,ℓ_g basis Y^*, X=Z=0. This proves the g×2 residual block invertible, independently of the leading pole block, for all h≥4. It handles t=h−1, giving residue S0≡1 modulo h.

## 4. Actual conclusion and limitation

The residual map just proved invertible is the actual Schur coefficient after elimination of the invertible leading-pole rank block. Thus at genuine finite scalar splits ζ≠0 the fiber-eliminated repair map is invertible. Choose finite internally distinct C_{i,r} near C_i (formula rational limit used only to detect nonzero), preserving all true local quotient ranks; then actual extra A motions at finite ε give the projected perfect tangent full rank. All factors nonzero; marked span independent by openness; exact quotient h-slot square follows as before.

Any number of complete clusters of size h+1 can be added alongside this ONE incomplete cluster, with distinct scalar means. Their leading blocks invertible; no residual kernel/cokernel, so cross-cluster regular terms cannot change the limit residual block (inverse leading poles vanish at ζ→0). This extends t by such multiples. Arbitrary later h-tail blocks also apply. We do NOT yet claim multiple incomplete clusters: their regular residual blocks can couple across different means, and no rank proof for that coupling has been given. Nor claim g≤h−2 here: its residual source has dim≥3, but in this coalesced two-group regular formula each source only supplies the two F forms, hence this particular repair cannot suffice without further geometry. No full AOP assertion.