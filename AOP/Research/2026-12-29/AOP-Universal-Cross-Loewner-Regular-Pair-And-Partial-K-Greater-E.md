# Universal independent cross Loewner rank, including a repeated pair and two linear regular rows; actual partial repair for K>e

Characteristic-zero symbolic theorem, pending independent audit. This note proves the full cross rank by exact kernel duality and lex induction, extends it to a pair sharing one coordinate on the same side, converts that pair into the two genuine regular H coefficients by Möbius change, and applies to the actual narrow reverse-core partial proof for all K>e at its optimal counts. Other partial counts K≤e handled separately. No Lean or universal AOP claim.

## 1. Universal rectangular cross theorem (with optional same-side repeated pair)

Source labels j=1,...,I, variable θ_j∈C^e, source fixed p_j∈C^r. Target labels m=1,...,M, target fixed row b_m∈(C^e)^*. Distinct scalar pairs (a_l,λ_l) over C; each cross numerator and denominator different, so D_mj=(a_m−a_j)/(λ_m−λ_j) nonzero. Consider

  C: (θ_j)_j ↦ (Σ_j D_mj p_j (b_m·θ_j))_m ∈ (C^r)^M.

In the ordinary case no repeated coordinates; in optional special case exactly two labels on SAME side are allowed/required to share one of the two coordinates (a or λ), with their other coordinate distinct and no cross-side equality. Other coordinates may all be generic distinct. Then for every e≤M,r≤I there exists a full min(Ie,Mr) rank witness respecting the prescribed pair. Also the one-sided boundaries e≥M,r≤I (row) or r≥I,e≤M (column) have expected full rank by the direct argument. No assertion when both dims exceed their counts. All rank witnesses are nonempty polynomial/rational-minor opens on the unrestricted parameters subject only to that one linear repeated-coordinate condition and nonzero-cross-difference opens; these parameter spaces irreducible.

### A. Boundary and sole special pair

If r≥I, choose p_j independent; outputs force each θ_j separately via full-column-rank B=(b_m) provided e≤M. Thus rank Ie. If e≥M, choose b_m independent so each source's scalar values at targets arbitrary independently; P=(p_j) spans C^r provided r≤I, giving rank Mr. This uses only D nonzero, so respects special pair. The equality group I=r,M=e is square full.

A special extra boundary in the induction is I=2,r=1 with BOTH source labels special (the corresponding target-only case M=2,e=1 follows by transpose exchanging source/target and r/e). Choose p_1,p_2 nonzero scalar. Ratio D_m1/D_m2 is a nonconstant function of target a_m if the two source λ equal, or of target λ_m if the two source a equal (their other coordinates distinct). Choose b_m coordinate rows, assigning each relation component up to two target rows with distinct such ratios; if M≥2e select two per component and ignore extras, if e≤M≤2e distribute M rows with 1 or2 per component. Each resulting 1×2 or 2×2 block has full rank, giving exactly min(2e,M); generic perturb distinct target values preserves it. If e≥M already boundary. Thus no forced failure when split cannot separate the designated pair.

### B. Exact cross Gale duality (no diagonals)

In strict interior e<M,r<I, take full rank P (r×I with columns p_j), B (M×e with rows b_m). Let Z (I×(I−r)) basis of ker P, Q (M×(M−e)) basis of ker B^T, their rows z_j,q_m. Set X=Θ B^T, Θ rows θ_j. Vanishing at target m means vector with entries D_mj X_jm belongs to ker P, so unique u_m∈C^{I−r} and

 X_jm=E_mj(z_j·u_m), E=1/D.

Every row of X in im B (as transposed row) is equivalent XQ=0. Substitution gives exact dual cross map

 (u_m)_m ↦ (Σ_m E_mj q_m(z_j·u_m))_j ∈(C^{M−e})^I.

Conversely a dual kernel element reconstructs X by the displayed formula satisfying row constraints, then unique Θ since B full column rank; original outputs zero. Both correspondences linear inverse, no diagonal variables or quotient ambiguities. Original source−target difference Ie−Mr equals dual source−target M(I−r)−I(M−e), so full min rank equivalent. The new source count is M, target count I, source width I−r, target width M−e; coefficient reciprocal swaps a and λ. A repeated pair stays same-side on the opposite side and swaps repeated-coordinate type. Given a dual witness, impose its P,Q frames full rank generically (nonempty open) and choose original annihilator bases P,B; no moment constraints here. This proves exact reduction both signs.

### C. Lex induction with honest cluster splits

Induct lexicographically on (I+M,e+r), covering ordinary and both special-pair types simultaneously. Strict interior only. In column sign Ie≤Mr, if M≥2e split off exact square group of r sources,e targets, remaining counts I−r,M−e positive and same column inequality ((I−r)e≤(M−e)r). Since M−e≥e, if remaining I−r<r use direct injection boundary, else strict or equal by induction (fewer labels). In row sign Ie≥Mr, if I≥2r do analogous split, remaining same row sign, I−r≥r; if remaining M−e<e use direct row boundary, else induction.

For either split keep both designated same-side labels in one package. On their side, chosen package size r (if source) or e (if target). If size≥2, either enough ordinary labels to exclude pair or include both; if size=1 and some ordinary exists, choose ordinary. Only impossible when that whole side consists of two special labels and size1, exactly boundary A. Thus no accidental separation of required equality. The package containing pair uses induction with that condition; other ordinary. To concatenate, within each package assign λ_l=package mean+ε λ_l^package, distinct means; shift a by package constants. This preserves same-side equality if present (both in one package), whether shared a or λ. After multiplying entire matrix by ε internal Loewner coefficients exactly those of package and cross-package entries vanish. Leading block diagonal has full min rank on SAME sign groups, hence expected rank of whole by a nonzero minor at finite ε. All cross differences nonzero and other distinctness generic; no incompatible parameter splittings.

If no split possible, in column case M<2e implies I<2r by ratio inequality; row I<2r implies M<2e. Thus both strict. Apply cross Gale duality B: total label count unchanged, new width sum (I−r)+(M−e)<r+e; both widths positive interior and valid bounds. Induction closes. This proves universal cross rank, ordinary or designated pair, without numerical rank samples.

## 2. Two actual linear regular coefficient rows via repeated denominator pair

Take M ordinary target labels and two special added target labels sharing finite denominator coordinate L, numerator A_0,A_1 distinct nonzero. Apply theorem to augmented cross matrix M+2 targets. All source and ordinary target λ differ from L and generic. Transform their scalar denominator by λ′=1/(λ−L). For ordinary target m and source j,

 (a_m−a_j)/(λ′_m−λ′_j)=−(λ_m−L)(λ_j−L)D_mj.

Scale source columns by λ_j−L and ordinary target rows by −(λ_m−L). For special target i, old D=(A_i−a_j)/(L−λ_j), source scaling and target scaling −1 gives A_i−a_j. Multiply that special row block by C_i=σ/A_i for a common σ≠0, yielding EXACT coefficient σ−C_i a_j, C0,C1 nonzero distinct. This operation preserves full rank; special relation rows b_{M+i} may be chosen independent when e≥2 (intersect generic independence open). Thus in independent coordinates the augmented cross

 ordinary outputs Σ_j [(a_m−a_j)/(λ_m−λ_j)] p_j b_m(θ_j),
 two regular outputs Σ_j (σ−C_i a_j) p_j H_i(θ_j)

has full rank min(Ie,(M+2)r) for suitable parameters, where H_i are any free independent row covectors at witness. More precisely its rank minor is a nonempty open on unrestricted ordinary a,λ,p,B and σ,C,H, since Möbius conversion gives an actual witness and rank rational in these parameters. Generic cross rank opens can therefore be intersected with other independent principal rank conditions sharing same ordinary labels and B. Here λ denotes the transformed finite values; the special infinity interpretation is only algebraic conversion, no physical infinite point retained.

## 3. True partial reverse-core counts and ordinary active principal case

Let h≥3,t=h+k,1≤k≤h,2≤e<h, r=h−e. q0=2(h+1)+t, active extra count K=ceil(e q0/h)−2(e+1) or floor, equivalently K=ceil(e(t+2)/h)−2 or floor. Since t≤2h and e<h, K≤2e (strict row ≤2e−1), and K≥e−2 (column ≥e−1). In this note assume K>e. Let I=t−K>0, active rows b_m (K×e) full rank nonzero. The actual partial pole in independent normalized y=(1,p_j) has K active target blocks dimension h with entries D_mj (p_j−p_m)b_m. Its regular nonextra outputs from the true physical quotient, after source rescaling, are

    πY D_i Θ H_i^T, D_i=diag(σ−C_i a_j), i=0,1,

π rank r, actual H_i core-derived independent row functionals. As proved in universal moment bridge, we may use independent coordinate first-row-normalized Y and free H covectors for rank proof, impose both exact Gale moments afterward, then choose normalized active core basis and GL(e) extra relation frame to match H exactly. No arbitrary physical H assumption.

Choose first e affine coordinates of p at K active labels so the active-active scalar Loewner square (dimension e, K labels) is invertible by independent scalar theorem (if not its parity exception below). The remaining r affine coordinates at all active labels set ZERO; at inactive labels choose them as free p_j^extra∈C^r. First e active-output rows involve active unknowns (Ke) by invertible principal matrix, plus arbitrary inactive terms. Eliminate active unknowns fully. The r ordinary output coordinates each active target now receive ONLY inactive variables since active extra coordinates identical0. Choose convenient π projection onto the r extra-coordinate rows of Y. Then the TWO regular outputs also receive only inactive variables: precisely the augmented cross theorem §2 with M=K, I inactive labels, source width e, target dim r, same ordinary D and B, last two H rows. Cross theorem applies also one-sided boundaries (if e≥K+2 impossible here; if r≥I direct injection). Its rank is full min(Ie,(K+2)r). The principal invertibility open and this cross rank open share scalar parameters and B, but both nonempty on common irreducible product (principal depends only active p-first, cross extra); intersect without assuming their convenient constructions coincide. Thus total rank Ke+min(Ie,(K+2)r)=min(et,Kh+2r). This is EXACTLY the required optimal partial rank: with column count Kh+2r≥et; with row count Kh+2r=et−s where s is the exact floor slack. No residual H rank left unproved in this parameter case.

The scalar theorem active exceptions at odd K are e=1 (excluded here), e=(K−1)/2 (would K=2e+1 impossible actual count), and e=K−2. Hence only exception κ=K−e=2 with odd e≥3. Address next.

## 4. Odd active exception K=e+2: exact single null/coker repair

At K odd labels, independent active scalar square dimension e=K−2 has generic rank Ke−1 by full Gale dual with P (K×2), Z (K×1). Normalize P rows to (1,α_m) with α distinct; Z rows z_j nonzero, Σz=0 when active Y normalized. Dual is skew matrix S_mj=E_mj(α_m−α_j) with own target row nonzero z factor. Skew K odd has rank≤K−1. Every deleted principal (K−1) minor can be made nonzero: pair remaining labels, coalesce numerator/denominator of E's chosen denominator within pairs (a in E reciprocal to D), distinct means, leading nonzero skew 2×2 each. Intersect these finitely many rank opens with generic conditions; nonzero kernel vector u then all u_m nonzero (principal deletion ranks force it). Thus exact one-dimensional original active kernel/coker by Gale bijection. Original reconstructed X=BΘ on this null has off-diagonal X_mj=E_mj z_j u_m and own diagonal fixed by P.

Explicit original coker f_m∈Q_first^*, Q_first=C^{e+1}, annihilating own normalized active mark y_m, is characterized by values

 f_m(y_j)=E_mj(α_m−α_j) u_j/z_j (j≠m), f_m(y_m)=0.

Indeed these row values annihilate Z by skew kernel equation so define a unique covector; D_mj f_m(y_j)=p_m·ξ_j with ξ_j=(−α_j,1) u_j/z_j, including diagonal zero; pairing on every X column in ker P^T then zero. The matrix F of rows f_m has rank e+1 and image u^⊥ in C^K since FY=S diag(u_j/z_j) has rank K−1 and that skew image. This is the actual active coker, not an abstract missing row.

For an inactive label j varying its first mark y∈Q_first, the coker functional on θ_j is coefficient T_j y with

 T_j=B^T diag(D_mj) F : Q_first→C^e.

The image of diag(D)F is hyperplane normal u^T diag(D)^(-1). Thus T_j rank e iff that normal does not annihilate both P columns, i.e.

 Σ_m u_m p_m / D_mj ≠0.

For fixed generic active data this is a nonzero rational vector function in inactive a_j (hold λ_j different from all active): distinct simple poles a_j=a_m with nonzero vector residues u_m p_m(λ_m−λ_j), no cancellation between distinct poles. Thus T_j generically onto for each inactive label; simultaneous rank opens with augmented cross theorem legal as above (parameter space irreducible). Each T_j kernel is 1D. Choose a normalizing first coordinate functional ℓ on Q_first nonzero on all active marks and all these finitely many kernel lines, possible outside hyperplanes. Normalize active marks accordingly; source-column scaling preserves active pole rank and coker covectors (target spans unchanged), X null formula uses correspondingly rescaled Z, still Σz=0, dual u unchanged if z rows scale. B and D remain, T_j onto; with ℓ(y)=1, T_j y can now be any vector in C^e by adjusting along its kernel. Thus by INDEPENDENT choice of first coordinates of every inactive mark, the single first-stage coker functional f on the inactive θ-space (dimension Ie) is arbitrary, without changing any extra coordinate or augmented cross map. This is actual affine normalization, not arbitrary output substitution.

Let C_aug denote the already proved full min(Ie,(K+2)r) augmented cross on inactive variables (extra p coords still zero at active labels). First active equations M0 x+N y (x active θ,y inactive) solvable for x given y and prescribed first outputs iff single coker equation f(y)=specified. All remaining ordinary+H rows equal C_aug y (no active contribution). If ROW with strict Ie>(K+2)r, choose f independent of rowspace C_aug (arbitrary as above). Then any target first and extra/regular values attainable by solving C_aug y and f(y) jointly, then M0 x; full row. If Ie≤(K+2)r (column, or equality perfect), C_aug injective. Before perturb the only total kernel is the one-dimensional original active null (y=0). To kill it, perturb EXTRA affine coordinates at active marks p_m^extra=ε w_m v with fixed nonzero v∈C^r and scalars w_m chosen such that Σ z_m w_m≠0. On this active null, first coordinate outputs unchanged; ordinary extra derivative at target m is

  Σ_{j≠m} D_mj (w_j−w_m) v X_mj = u_m v Σ_j z_j w_j

using X_mj=E_mj z_j u_m and Σ z=0, thus nonzero actual ordinary component (u nonzero, v nonzero). There are also augmented regular derivative entries, which are allowed and do not erase this nonzero vector w_aug. At unperturbed tuple the image with first outputs zero is exactly C_aug(ker f), since arbitrary active solution has no contribution to other rows. If w_aug not in im C_aug it is automatically outside; if inside, injectivity gives unique nonzero preimage y0 and choose the arbitrary f with f(y0)≠0. (w_aug depends on active null and chosen extra perturb, independent of first inactive coordinates controlling f; H free coefficients fixed.) Thus derivative of actual null not in current full image. Standard first-order rank repair kills that single kernel at finite ε (nonzero augmented minor). Equality perfect covered as both signs. This establishes true optimal partial rank also for the odd exception, without requiring active square invertibility.

## 5. Exact physical normalization and actual regular H basis

All rank proofs above were on independent (a,λ,Y,B,π,Hfree,σ,C_i) parameters, using normalized first row1 but not requiring actual second row a. The two moments can be imposed on the actual Z basis of ker Y (dimension k−1) by the universal stacked moment method even with Σz=0 already: for each deletion choose k−1 pairs of surviving labels with z=+basis and −basis in each pair and distinct a; then Σz=0 and stacked (z,a z) deletion full rank. Thus nonempty generic opens in linear constraint Σz=0, which is exactly the rank-full normalized annihilator frame space ( irreducible, choose basis of ker Z^T starting1). Intersect with nonempty augmented rank open (and active B generic deletion rank). Pick all-nonzero moment-kernel weights; scale Z, dual X columns and Y inversely as proved in moment bridge. Regular H rank invariant because Y′ D_i X′^T l=G Y D_i X^T l (diagonals commute); for independent normalized original sequences the same source rescaling and target quotient changes give equality. Thus choose actual Y′ beginning with 1,a; carry π across G. Since π rank r, perturb if needed generically so U=ker π has independent first and second restrictions, preserving the just proved combined rank (open condition). Choose normalized core active basis of U distinct second ratios avoiding all scalar poles, then complete. This fixes the true H_0,H_1 from D_i and core scalar formula; they are independent (distinct coordinate ratios). The two free special covectors used above are independent by common generic cross open; lift to l_i with B^T l_i=H_i^free. Adjust B basis S exactly so B′^T l_i=H_i^actual, preserving pole/X and regular rank with source coords transformed, literal standard core relation rows (we choose physical last configuration accordingly). No arbitrary H vectors substituted after physical marks fixed. All auxiliary independent p′ coordinate choices now realize actual normalized B factors and extra scalar C=s/a of prior reverse-core proof. Use finite distinct λ,a, finite ζ near scalar cluster, actual internally distinct C_{i,r} near constants (all actual denominators nonzero), then finite actual A motion. The proven LIMIT of pole+regular rows has the full rank required, which persists actual finite. Common generic conormal rank h and physical nonzero last marks from core relation frame as previously audited. Thus the genuine optimal partial weighted row/column rank at K>e, not just leading pole, follows for arbitrary narrow t=h+k,1≤k≤h,2≤e<h.

Cases K≤e need their own proof (previous one/zero-free and ongoing exact extension), width e=1 ordinary theory separate; no global all d or adjacent h−1 claim until those and actual full h square combined at same base by generic open logic. No numerical-only or Lean assertion.
