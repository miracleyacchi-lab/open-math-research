# Loewner–Gale duality for the actual reverse-core pole map, and a family of smaller full squares

Characteristic-zero symbolic proof, pending independent audit. In the reverse projected linear core of two full slices and t extras, the earlier full h-square proof used t multiple h+1. This constructs additional full h-slot squares with t=h+k whenever 2≤k≤h divides h, via exact kernel duality of the genuinely derived scalar-pole map (not an arbitrary matrix-rank heuristic). Core chart dims A=t+2, B=h+1, C=2; S0=h+t+2 and residue k+2 mod h. For example when h is even, k=2 gives residue4 with t=h+2; more generally divisors k produce unbounded residues and smaller core widths. After full square arbitrary h-tail extension applies. No optimal partial widths claimed from this lemma alone.

## 1. Actual reverse-core pole map in convenient coordinates

Use the exact reverse-core split, pair-kernel and two-slice formula previously audited. For full relation width h with t extra labels, each extra's row b^m∈C^h and its normalized B-factor y_m∈C^{h+1}, with physical second coordinate a_m≠0. All the extra scalars approach one common σ≠0 via s_m=σ+ζ λ_m, λ distinct; binary C_m=(σ+ζ λ_m)/a_m. Take valid common-C_i auxiliary limit in two full groups as before, then eliminate h scalar-fiber vars per extra, leaving ht relation vars θ_j∈C^h and h-dimensional targets C^{h+1}/span(y_m). Within this scalar cluster, the sole leading ζ-pole block is the offdiag extra terms. At output m weight of source j≠m is nonzero target scalar times

(C_j−C_m)/(λ_m−λ_j) · (b^m·θ_j) [y_j].

Here the binary bracket from the actual normalized slice difference provides C_j−C_m and a nonzero factor depending only on m,C0,C1. At ζ=0 this difference equals σ(a_m−a_j)/(a_j a_m). Multiply the source and target coordinate blocks by appropriate nonzero a_j, a_m and constants. Therefore maximal pole rank is exactly equivalent to the square linear map

θ ↦ ([Σ_{j≠m} D_mj (b^m·θ_j) y_j] mod y_m)_m,
D_mj=(a_m−a_j)/(λ_m−λ_j).

All a values pairwise distinct nonzero, all λ distinct in the construction below. Changing the common B-coordinate basis applies an invertible map to each quotient, so y_j may be expressed in actual normalized chart coordinates with first coordinate1 and second a_j; the previously derived slope/scalar relation exactly preserved. Core common normalized B-basis marks can be freely chosen independently with their own designated binary coords generic; their regular contributions do not affect this pole determinant.

A successful full rank at this pole gives the actual full reverse-core repair determinant by choosing finite ζ and finite internally distinct core C values, and then genuine extra A motion ε, as previously audited.

## 2. Exact kernel duality

Let c=h+1, t=h+k, k≥2. Let matrix B (t×h) have rows b^m, rank h, and let P (t×k) have rank k with im B=ker(P^T). Write p_j∈C^k for its row vectors, assume every p_j nonzero. Let Y (c×t) have columns y_j, rank c, and Z (t×(k−1)) have independent columns spanning ker Y; denote rows z_j∈C^{k−1}. In particular since first two Y rows are 1 and a=(a_j), we require Σ z_j=Σ a_j z_j=0.

For source θ form matrix X=BΘ with Θ columns θ_j, so X_mj=b^m·θ_j. Its columns lie in ker P^T. Vanishing of output m of the pole map means Σ_{j≠m}D_mj X_mj y_j=α_m y_m for some scalar α_m. The vector with coordinates D_mj X_mj off the own column and −α_m at the own column therefore belongs to ker Y. Write it Z u_m for unique u_m∈C^{k−1}. Thus OFFDIAGONAL entries satisfy the exact relation

X_mj = E_mj (z_j·u_m),   E_mj=(λ_m−λ_j)/(a_m−a_j),   m≠j,

where own diagonal X_jj still unconstrained by the output equation. Applying P^T to each column j gives

Σ_{m≠j} E_mj (z_j·u_m) p_m + X_jj p_j=0.

Since p_j≠0, this is equivalent to the vanishing of the following dual quotient map on u:

u ↦ ([Σ_{m≠j} E_mj (z_j·u_m) p_m] mod p_j)_j.

It is square, with t(k−1) source and target dimensions (each C^k/span p_j). The kernel correspondence is bijective. Indeed any original θ kernel gives the unique u above; conversely a solution u of the dual quotient equations determines offdiagonal X, then unique X_jj to enforce its column constraints. Those constraints give the unique Θ because B is a basis of ker P^T. The constructed offdiagonal plus diagonal α from Z u satisfy original quotient equations. If u=0, offdiagonal X=0 and nonzero p_j kills every own X_jj, so θ=0. This uses real relation kernels, no assumed generic rank. Thus actual maximal rank of the original h-pole map is EXACTLY equivalent to trivial kernel of this smaller dual (k−1)-parameter pole map.

## 3. Construct nonsingular dual when t divisible by k

Assume k divides h, hence t=h+k is divisible by k, and there are at least two groups. Choose P freely with any k row vectors independent (e.g. Vandermonde distinct points), hence rank k and each nonzero. Choose B any basis of ker P^T (all its rows may be taken nonzero; indeed a row identically zero would mean e_j∈im P, impossible because the other rows of P span C^k). Partition labels into groups of exactly k labels. Assign a_j distinct nonzero group means in an auxiliary limit ξ=0 and actual a_j(ξ)=mean_group+ξ μ_j, nonzero distinct slopes within each group. Let λ_j be globally distinct fixed scalars. Construct Z(0) on each group by any complete (k−1)-dimensional circuit of k nonzero vectors summing to zero (standard basis and negative sum), so every k−1 in group independent. Then Σ z_j(0)=0 and Σ a_j(0)z_j(0)=0 because a mean fixed within each group. For finite ξ make exact both constraints as follows: take two labels u,v in different groups, add Δ to z_u and −Δ to z_v, with

Δ=−Σ_j a_j(ξ) z_j(0) / (a_u(ξ)−a_v(ξ)).

This is O(ξ) with regular denominator, keeps Σ z=0, makes Σ a z=0 exact. Each grouped any-(k−1) row minor remains nonzero near ξ=0. In particular rank(Z)=k−1. Since 1 and a are independent and orthogonal to Z, choose the c=t−k+1=h+1 rows of Y as a basis of ker Z^T whose first two rows are exactly all-ones and a. Its columns then actual normalized B-vectors with second coordinate a_j, all nonzero; no assumption of full independent Y columns beyond rank c.

In the dual map scale all output rows by ξ. Within a group, E_mj=(λ_m−λ_j)/(a_m-a_j) has simple pole with nonzero residue; across groups regular. At each target j in a group of k labels, the k−1 other p_m classes form a basis of C^k/span p_j. At each source m, the k−1 outgoing row vectors z_j from its group form a basis of (C^{k−1})^*. Thus each group leading block invertible by exact edge contraction: zero outputs force every nonzero edge scalar times (z_j·u_m)=0 in its independent target direction, then outgoing dual basis forces u_m=0. Therefore the leading dual matrix is block diagonal invertible over all groups. For genuine finite ξ≠0 small enough, all a_j distinct nonzero, both global Z constraints exact, and dual determinant nonzero. At these actual finite values, the exact duality gives full original pole map rank h t. The auxiliary a coalescence is only used to prove nonzero rational determinant, not as a singular physical core chart.

## 4. Consequence for pure reverse-core witnesses

With the constructed fixed normalized y_j, B rows, a_j,λ_j, choose actual extra C_j=(σ+ζ λ_j)/a_j. Choose σ nonzero and generic core scalar coordinates avoiding its limiting products; avoid C_j limits equal to the two group C constants. Then the leading ζ output after the true reverse-core fiber elimination is exactly the full-rank pole map in §1. Finite ζ≠0, finite internally distinct core binary C values near their constants, and finite actual A motion invert the full projected tangent repair as before. This yields genuine full h-slot weighted square in retained coordinates on q0=2h+2+t labels, with physical last factors and actual discarded coordinate pure marks.

Thus whenever k|h and 2≤k≤h, projected core with t=h+k pair slices proves full square at residue S0≡k+2 mod h. Arbitrary common projected h-tail blocks (earlier audited extension for full linear wide core plus arbitrary pair slices) attach thereafter. The construction even permits any t divisible k with integer h=t−k≥k by the same duality, though the stated width reduction is t=h+k. For k not dividing h, the dual pole construction above has incomplete groups and no claim is made. Numerical reconnaissance found rank deficiencies in the unrestricted single-cluster pole ansatz at t=2h+1 and t=h+2 with odd h; these are not used as proofs of failure of general geometry. All complete AOP or partial e-width consequences require their own room/packing checks.

## Addendum: a rigorously repaired incomplete dual cluster, k|(h+1) with at least four full groups

There is a second explicit family beyond exact divisibility k|h. Let k≥3 and h=F k−1 with F≥4, so t=h+k=F k+(k−1). Partition the dual labels into F full clusters of size k and one incomplete cluster I of size g=k−1. We construct a full dual determinant. This is a genuine Schur repair of the incomplete cluster, not a generic assertion for all k,t.

### A. Split dual kernel and cokernel

Use the exact Gale dual in §§1–2. For each group G choose a nonzero distinct mean A_G of the original a coordinate, and perturb a_m=A_G+ξ λ_m (all λ_m globally distinct). Thus after multiplying the dual output rows by ξ, its leading within-group reciprocal weight is exactly 1, off-group entries start order ξ with coefficients (λ_m−λ_j)/(A_G(m)−A_G(j)).

Set p_n^I=e_n in C^k and z_n^I=e_n in C^g for n=1,...,g (naturally z-dimension k−1=g). They are kept fixed also after imposing global Gale constraints. Each full group's p vectors form a basis of C^k and its z rows have any k−1 independent. Hence every full leading block invertible. In the incomplete group, target n sees independent p_m classes for m∈I\{n}, and source m sees z_n evaluations for n≠m within I (each coord except m); thus its leading kernel consists of one scalar direction u_m=e_m at each source, and its cokernel at each target is one-dimensional C^k/span{p_n^I}. Identify this cokernel by last-coordinate projection π. Its entire leading within-incomplete map is EXACTLY constant in ξ, no direct next coefficient, because μ=λ implies within weights identical1 and its z,p fixed. All other off-group contributions begin order ξ.

Eliminate the invertible leading full-group blocks. To order ξ² on the incomplete residual kernel/cokernel the induced map is the sum of paths incomplete-source → one full block inverse → incomplete-target, with the negative Schur sign. Indeed each cross block orderξ, full inverse regular at ξ0 and block diagonal at limit; any path through two full groups is higher order. Then eliminate the within-incomplete invertible leading block (rank g(g−1)): no orderξ term remains there, so no additional correction at orderξ². We explicitly compute that residual below. A full-rank coefficient implies actual dual full rank for finite nonzero ξ.

### B. Exact residual coefficient from one repair full group

Choose a designated repair full group whose z_f (f≤g) are standard basis of C^g, z_k=−sum, a full circuit. Let p_f^F form a freely chosen basis of C^k, and expand p_m^I=Σ_f c_fm p_f^F. Set l_f=π(p_f^F); then Σ l_f c_fm=0. Choose all l_f nonzero as will be explicit. Write λ_m^I for incomplete labels' slopes and λ_f^F for this group's. Its mean A_F distinct from A_I.

For source m residual u_m=e_m, cross output to full target j is (λ_m^I−λ_j^F)/(A_I−A_F) times (z_j^F·e_m) times [p_m^I]. The full-group inverse gives the compensating source f first-order vector
u_f= − c_fm/(A_I−A_F) (λ_m^I I−L_f)e_m,
where L_f is the linear operator on C^g whose dual eigenfunctionals z_j^F, j≠f, have eigenvalues λ_j^F. This is verified edge-by-edge: full target j uses p_f basis classes for f≠j, and z_j values at each such source are prescribed uniquely to cancel the given cross output. In the standard z basis, for f=m we have L_m e_m=λ_k^F e_m; for f=k we have L_k e_m=λ_m^F e_m; for any other f≤g, L_f e_m=λ_m^F e_m+(λ_k^F−λ_m^F)e_f, because the dual rows except f fix the other coordinates and their star sum fixes the f coordinate.

Transferring these compensating vectors back to incomplete target n through cross edges gives residual coefficient, including Schur sign,
R_nm^F = (A_F−A_I)^(-2) Σ_f l_f c_fm (λ_f^F−λ_n^I) e_n^T (λ_m^I I−L_f)e_m.
Let w_f=λ_f^F−λ_k^F for f≤g, and d_n=λ_n^F−λ_n^I nonzero. Substitution of the preceding L formula, using Σ l_f c_fm=0, gives exactly (after dividing row n by d_n and the common positive formal factor (A_F−A_I)^(-2)):
- offdiag n≠m: R'_nm=w_m l_n c_nm;
- diag: R'_mm=−Σ_{f≠m, f≤g} w_f l_f c_fm.
In particular weighted column sums Σ_n w_n R'_nm vanish, but no claim that one such group alone fills. Original residual left annihilator vector for this single group has coordinates w_n/d_n.

### C. Two repair groups together invert the residual

Take two distinguished full groups, with distinct fixed finite nonzero means different from A_I. For each choose all l_f=1. In group1, for every column m<g take only c_gm=1 off-diagonal in the first g rows, other offdiagonals zero; for last column m=g take none. In group2, take only c_1g=1 and all other offdiagonals zero. In both choose first g diagonal entries equal to 2, last row c_km=−Σ_{f≤g} c_fm. Thus C=(c_fm) rank g, spans kernel of l^T. Realize this actual pair of bases p_f^F as follows: choose linear isomorphism of C^k sending the columns of C to p_m^I=e_m and a complementary vector with l-value1 to e_k. Then columns of that isomorphism are p_f^F, with π(p_f^F)=l_f=1 and exact expansion coefficients c_fm. Hence no arbitrary coordinate-expansion assumption.

By B, group1 residual columns m<g each have exactly two entries at rows m,g, nonzero, linearly independent; last column zero. Their image is the hyperplane annihilated by vector α^(1)_n=w^(1)_n/d^(1)_n. Group2 residual has only last column, with nonzero entries rows1,g. Its vector is outside group1's image if α^(1)_1/α^(1)_g ≠ α^(2)_1/α^(2)_g. Choose all λ globally distinct and satisfying that inequality, a nonempty open (these ratios vary with repair-group slopes). Thus the sum of these two residual contributions is invertible: first g−1 columns span the previous hyperplane, last is outside. The different common factors (A_F−A_I)^(-2) are nonzero and do not change this argument. This works for g≥2, i.e. k≥3; for k=2 it would be impossible and corresponds to the known skew-odd obstruction.

### D. Impose global Gale constraints without destroying repair

At ξ=0 the two designated repair groups' z circuits each sum0, while incomplete z^I has sum w=(1,...,1). To impose Σ z=Σ a z=0, reserve two more full groups at means +R and −R, R large, with prescribed z sums S_+=−(1+A_I/R)w/2, S_−=−(1−A_I/R)w/2. Then S_++S_−=−w and R(S_+−S_−)=−A_I w. All other optional groups use circuits with zero sum at any additional distinct far means proportional to R. For each balancing group choose generic independent first g z rows and last row prescribed sum minus their sum; any g rows independent is possible for the limit −w/2 (coordinates of prescribed sum in chosen basis avoid 1) and persists for large R. Their leading inverse blocks are bounded. Choose their p bases and λ generic fixed values; then each of their residual contributions has factor (A_F−A_I)^(-2) tending to zero as R→∞, and the coefficient inverse matrices bounded. The two designated repair residual maps stay fixed and invertible in sum. Hence for finite sufficiently large R the TOTAL residual coefficient remains invertible, while both global constraints hold at ξ0 exactly. No inconsistent independent degenerations are combined.

Finally at finite ξ impose both global constraints exactly as in §3 main proof: adjust two z rows, one in each balancing group of distinct mean, by Δ and −Δ with Δ=−Σ a(ξ)z(0)/(a_u(ξ)−a_v(ξ)). This regular O(ξ) correction leaves all leading group minors unchanged and does not affect the incomplete or designated repair z rows. It also leaves the order-ξ² residual Schur coefficient computed above unchanged (full-block inverse evaluated only at leading order; corrections enter higher orders). Thus the full dual determinant is nonzero at genuine finite ξ by invertibility of the residual coefficient after eliminating leading blocks. Construct Y as basis of ker Z^T with normalized rows 1,a, B as basis of ker P^T; every p_j nonzero, full groups span so no B row identically zero. Original Loewner pole matrix full by the exact Gale duality. Apply to actual reverse-core scalar poles as in main proof.

This proves a full mixed h square with t=h+k for k|(h+1), (h+1)/k≥4 and k≥3, beyond previous k|h. Residue S0≡k+2 mod h, reduced width t+2. Arbitrary later h-tail extension applies. No assertion for other incomplete sizes, k=2 odd obstruction, or partial relation packing without further proof.

## Addendum II: arbitrary incomplete dual size when sufficiently many full groups are available

Let k≥3, t=h+k=F k+g, with 1≤g<k and F full groups, one incomplete. Put r0=k−g≥1. There is a full reverse-core leading pole rank under the explicit sufficient condition F≥r0+3 if g≥2, or F≥r0+2=k+1 if g=1. This extends the previous g=k−1 case (F≥4) to arbitrary incomplete remainder, including g=1 for k≥3. It covers, e.g., k sufficiently small relative to h (F≥k+1 is a uniform sufficient gate for all incomplete g≥1). No assertion for insufficient F, and the k=2 odd skew obstruction remains.

The same exact Gale dual (§2 of main note) applies. Use a_j means (ξ perturb) partition into F k-label full clusters and one g-label incomplete I. Fix p_m^I=e_m∈C^k and z_m^I=e_m∈C^{k−1} for m=1,...,g. Each full cluster has basis p_f and a spanning z family with every k−1 independent; intra slopes μ=λ so all leading within-cluster edge weights=1. After scaling dual outputs by ξ, leading full blocks invertible, incomplete leading kernel at source m consists of u∈C^{k−1} whose first g coordinates vanish except possibly u_m. Denote its r0 coordinates by own scalar u_m and free coords u_a, a=g+1,...,k−1. Target residual space is R=C^k/span{e_1,...,e_g}, dimension r0, realized by projection π to last r0 coordinates. Initial incomplete block exact constant, along with all original argument. Eliminating full blocks gives first nontrivial residual at order ξ² via paths through one full group, no extra correction at this order after eliminating the within-incomplete leading invertible block.

For a repair full group take standard circuit z_1,...,z_{k−1}=basis, z_k=−ones. Expand p_m^I=Σ_f c_fm p_f^F and set v_f=π(p_f^F), so Σ_f c_fm v_f=0. Let λ^F_f full-group slopes, λ^I_m incomplete, w_f=λ_f^F−λ_k^F (f≤k−1), d_n=λ_n^F−λ_n^I≠0. Precisely as in preceding addendum, eliminating full group on the cross source gives the induced correction −c_fm/(A_I−A_F)(λ_m^I I−L_f)u, where L_f has dual eigenvectors z_j^F, j≠f with eigenvalues λ_j^F. On coordinates u∈C^{k−1}, write D_λ=diag λ^F_1,...,λ^F_{k−1}. Then
L_f u = D_λ u + e_f ℓ(u) for f≤k−1,
L_k u = D_λ u,
where ℓ(u)=Σ_j(λ_k^F−λ_j^F)u_j=−Σ_j w_j u_j. Indeed all coordinates except f keep their basis-eigenvalue components, and the dual star row −ones forces the compensation at f; when f=k all basis directions are eigenvectors. Cross transfer into incomplete target n followed by projection π then has exact coefficient from source m
(A_F−A_I)^(-2) Σ_f (λ_f^F−λ_n^I)c_fm v_f · z_n^I(λ_m^I I−L_f)u.
Divide row n by d_n and the common mean factor (for display only). Since source u has all other first-g coords zero, this simplifies to
- n≠m: −c_nm v_n ℓ(u);
- n=m: −u_m Σ_{f≤k−1} w_f c_fm v_f − c_mm v_m ℓ(u).
These are direct formulas for each desired repair group; no generic-rank unproved assumption.

### A. Deliver all free source coordinates in separate target directions

Reserve r0−1 full repair groups, one per first r0−1 directions of R. For group j choose p_m^F=e_m+e_{g+j} for m≤g, p_k^F=e_{g+j}, and fill the remaining f=g+1,...,k−1 with the other r0−1 complementary coordinate directions to obtain a basis of C^k. Then c_fm zero except c_mm=1,c_km=−1, and v_m=v_k=e_{g+j}. Offdiag residual zero. Diagonal residual equals
 e_{g+j} Σ_{a=g+1}^{k−1} w_a u_a,
with nonzero common and per-target row scales before the display normalization. Crucially the own component u_m cancels exactly. Choose the free w-vector of those r0−1 groups independently spanning the free coordinates (λ values may still all be distinct; it is a nonempty open). This produces an invertible diagonal-by-label map from the r0−1 free source coordinates at every m to the first r0−1 target directions. If r0=1 there are no such groups and no free coords.

### B. Remaining own scalars to the last target direction

For g≥2 reserve two more repair groups. Choose their p_f^F basis so that for f≤g and f=k the projected vectors v_f all lie along the LAST complementary direction e_k, with nonzero scalar (take all 1); c_fm uses only those f indices. Fill the remaining r0−1 p columns with independent complementary directions; their coefficients in c zero. One can realize any rank-g matrix C of the used (g+1) rows with column sums0 by linear isomorphism in the subspace spanned by first g and e_k, as in the preceding addendum. Thus on the remaining source own scalar u_m, the residual in last target direction is exactly the g×g matrix of the previous repair (all w free variables zero here). In group1 take offdiag c only from columns m<g to row g, last col offdiag zero; group2 offdiag only last col to row1. Diagonal2, star row chosen to sum0 ensure valid C. The respective row-scaled matrices have weighted left annihilators and rank structures computed previously; choose actual λ slopes so their true left ratios differ and their sum invertible. Extra dependence on the source free components is allowed in this last target direction; the total residual block is triangular because §A has no own-component terms, so full rank.

For g=1, there is only one own source scalar. Use just ONE repair group for the last target e_k: choose p_2^F=e_1+e_k, p_k^F=e_k, fill other p columns to a basis (possible k≥3); then c_{2,1}=1,c_{k,1}=−1 and c_{1,1}=0. The displayed diagonal residual on own u_1 equals −w_2 e_k u_1 up to the nonzero row/mean factors, hence nonzero. Thus full own recovery also for g=1,k≥3. This explicit repair is impossible at k=2,g=1 because there is no free index2<k, in line with the structural skew obstruction (no claim there).

### C. Global Z constraints and genuine finite choices

The repair groups all use full circuits z with zero sum; incomplete z sum equals w=Σ_{n=1}^g e_n in C^{k−1}. Reserve two more full balancing groups at means R and −R with R large, prescribing sums −(1+A_I/R)w/2 and −(1−A_I/R)w/2 respectively. This enforces Σ z=Σ a z=0 exactly at ξ=0. Choose generic first k−1 z rows and last row prescribed sum minus their sum; all k−1 independent possible at limiting −w/2 and remain so for large R. Their leading inverses bounded, their residual contributions scale (A_F−A_I)^(-2) and vanish as R grows. Any surplus full groups use circuit sums0 at further distinct far means, same suppression. The designated repair group sum is an invertible actual residual by A/B; hence for finite sufficiently large R the total residual coefficient invertible even with balancing groups. Choose all λ globally distinct with the indicated nonzero determinants (finite opens). At finite ξ enforce exact two global constraints as before by O(ξ) opposite changes in two balancing labels of distinct means; this leaves every leading inverse and its Schur residual coefficient unchanged and leaves incomplete labels fixed.

Thus the actual scaled dual matrix has invertible residual at order ξ² after its leading blocks, no unaccounted lower-order terms: original incomplete block constant and off-group cross terms order ξ, full inverse leading block direct sum. Further Schur of incomplete leading image adds only higher orders. A finite ξ yields full rank and exact Gale constraints. Construct Y normalized first1, second a and B as bases of the exact annihilator spaces; reverse-core original pole then invertible by the proven bijective kernel duality. Use finite nonzero original scalar-cluster perturbation and actual projected mark motion as previously. This is a symbolic full h-slot square at t=h+k with the explicit quotient/remainder group condition above; no arbitrary t claim. In particular if k≥3 and floor((h+k)/k)≥k+1, all incomplete remainders g≥1 satisfy these sufficient thresholds (and g=0 handled by main proof). Thus many small k values up to order sqrt(h) get width t=h+k instead of the broader O(h²) construction, including cases k not dividing either h or h+1.

## Addendum III (improved sharp sufficient group gate): balance Gale constraints by harmless scalar row rescaling

The two additional balancing full groups in Addenda I and II are unnecessary. In fact the exact dual rank condition

\[\operatorname{rank}\bigl[(u_m)\mapsto ([\sum_{m\ne j} E_{mj}(z_j\cdot u_m)p_m] \bmod p_j)_j\bigr]=t(k-1)\]

is invariant under multiplying each individual z_j by any nonzero scalar: the entire output block indexed by j is multiplied by that scalar, and no other output block changes. This is an exact identity at all finite parameter values, so no new pole or Schur computation is needed.

Use the unscaled standard z circuits in all full groups as in Addendum II. The designated repair groups there give an invertible residual before imposing global Gale constraints. Any surplus groups may be assigned distinct far means and arbitrary fixed generic p bases, slopes, and standard z circuits; their order-ξ² residual contributions are suppressed as O(R^(-2)), preserving invertibility for finite large R. Thus the dual rank proof without Gale constraints already works with exactly r0+1 designated full repair groups for g≥2, or r0 designated full repair groups for g=1 and k≥3. In either case there are at least TWO distinct-mean full groups (r0≥1 in the first case, r0=k−1≥2 in the second).

Now impose both exact Gale constraints purely by nonzero scaling of z rows, without adding any groups. At ξ=0 write W=Σ_{m∈I} z_m, and choose any two full groups F1,F2 of means A_1≠A_2. Prescribe their scaled row sums S_1,S_2 as the unique solution to S_1+S_2=−W and A_1 S_1+A_2 S_2=−A_I W. All other full group sums remain zero. For a standard circuit z_1=e_1,...,z_{k−1}=e_{k−1},z_k=−(1,...,1), any prescribed sum S∈C^{k−1} is realized by nonzero scalars s_k=a, s_j=S_j+a (1≤j≤k−1), choosing a outside the finite forbidden set {0,−S_j}. This leaves every z line, and hence every output-block rank, unchanged.

At finite ξ choose a_j=A_group+ξλ_j exactly as in the dual degeneration. Keep all row scales just chosen fixed except the first k−1 rows in F1 and the first k−1 in F2. For each coordinate j, these adjustable scale rows have z=e_j, so the two global sums in that coordinate are a linear system in their two scales, with coefficient matrix [[1,1],[a_{F1,j},a_{F2,j}]]. Its determinant tends to A_2−A_1≠0. Solve it exactly as a function of ξ; the scales converge to their already chosen nonzero values and so remain nonzero for finite sufficiently small ξ. This establishes both Σ z_j=0 and Σ a_j z_j=0 simultaneously and exactly. The actual finite dual rank remains full by the row-scaling invariance. All desired p rank and z rank conditions are unchanged.

Consequently the original reverse-core full weighted h-slot square at t=h+k, k≥3, 1≤g=t mod k<k, F=floor(t/k), now follows under the improved explicit gates:
- g≥2: F≥k−g+1;
- g=1: F≥k−1.
The complete g=0 case is the earlier exact group proof; k=2 odd remains excluded by the skew obstruction. In particular g=k−1 only needs F≥2, replacing the prior F≥4. For every k≥3 satisfying F≥k−1 all residues are covered, since k−g+1≤k−1 for g≥2. This achieves a uniform sufficient order-√h width-reduction gate, strictly stronger than Addendum II. No claim for arbitrary partial relation-width packing or insufficient F. The proof is symbolic; no numerical rank test used.


## Addendum IV: first-order repair by paired and triple incomplete groups

A different exact construction gives full h-slot reverse-core squares when t=h+k=Fk+q(k−1), k≥3, F≥0, q≥2, F+q≥3. This includes t=3(k−1), h=2k−3, with no full groups, hence some cases where the prior same-remainder Schur thresholds do not apply. It is a full-square theorem only.

Partition t labels into F full groups of k and q incomplete groups of k−1. Choose a_j=A_G+ξλ_j as usual, distinct nonzero group means and globally distinct λ. All full p groups are bases of C^k, all full z groups standard circuits. For each incomplete group G choose any hyperplane P_G in C^k with normal functional n_G and choose p_i^G, i=1,...,k−1, a basis of P_G. Set z_i^G=e_i in C^{k−1}. At leading order (all dual rows multiplied by ξ), every incomplete group has rank (k−1)(k−2); its kernel source i is span e_i, and its target cokernel at i is C^k/P_G (use evaluation n_G). Exactly this within-group leading block is constant in ξ. Eliminating full blocks and incomplete leading invertible ranges adds nothing to the first-order residual, since off-group blocks are order ξ and the Schur correction is quadratic.

Between incomplete groups G,H the first-order residual from source i in G to target j in H is

  δ_ij ((λ_i^G−λ_j^H)/(A_G−A_H)) n_H(p_i^G).

Thus for each label i independently the cross matrix on q group scalars has zero diagonal. Partition q into disjoint pairs if even, and pairs plus one triple if odd. For each pair select distinct normals and bases so that cross evaluations all nonzero. For each triple select three independent normals (possible k≥3), and choose its three bases on corresponding hyperplanes. For fixed label i the 3×3 offdiagonal determinant is the common nonzero product of three reciprocal-weight edge factors (symmetric by swapping source and target) times

  n_2(p_i^1)n_3(p_i^2)n_1(p_i^3) + n_3(p_i^1)n_1(p_i^2)n_2(p_i^3).

For one label this polynomial is nonzero: choose each p_i^G in its own hyperplane with the two other normal evaluations both 1, possible by independence. Such vector can be extended to a basis of its own hyperplane. The product parameter space of bases is irreducible, so intersecting the finitely many nonzero polynomial opens for every label and for bases gives simultaneous nonzero triple minors. Pair minors follow by the same elementary nonzero-open reasoning. No assumption on unrelated generic tangent subspaces.

Choose a second parameter δ; group means within each designated pair or triple tend to the same distinct fixed central mean with different δ slopes, while means of different designated pairs/triples and full groups remain separated. For finite δ the preceding ξ degeneration is legal. Multiplying first-order residual by δ gives at δ=0 exactly direct sum across designated pairs/triples and labels i of the invertible 2×2 or 3×3 scalar matrices just proved. Hence choose finite δ with invertible first-order residual; then finite sufficiently small ξ gives original full dual rank. This is the actual rank proof, not a simultaneous conflicting limit: δ controls distinct means, then ξ controls within-group scalar slopes.

Finally the exact Gale conditions on Z can be imposed without changing dual rank by the row-scaling invariance of Addendum III. For each coordinate j there are q+F≥3 rows equal to e_j, one per incomplete/full group. The remaining F full-group star rows are −ones; assign arbitrary nonzero scales to them. For each j independently choose scales of its e_j rows solving the two linear equations for total j-coordinate sum and its a-weighted sum (negatives of the known star contributions). The 2×(q+F) coefficient matrix has columns (1,a_label) and any two are independent at the genuine finite ξ,δ values. The affine solution set is nonempty and every coordinate may be varied: its kernel has, for each chosen coordinate, a relation supported on that coordinate and two others with all coefficients nonzero, because any two columns independent. Thus the affine solution space is not contained in any coordinate-zero hyperplane; finitely many such hyperplanes are avoided over C. All scales simultaneously nonzero, both Gale constraints exact. All z ranks retained, original p full rank obtained since distinct hyperplanes from a designated group span C^k (add additional full groups if present). Then construct Y and B as in main proof; physical reverse-core witness and arbitrary h-tail extension follow exactly as before.
