# Central fractional exterior-only completion by actual diagonal commutator pencils and mechanical relay

30 December 2026 JST. PAPER result, no Lean. This is a new genuine rank theorem for the UNOWNED residual last columns of the mixed local model, **not the full local all-q theorem** when positive own residual remains. It handles proportional normal/output remainders, not just the small-remainder Plücker gates.

Let dimensions a,k,C, own count p=mk+ρ, m≥1, 1≤ρ<k, e=k−ρ, p≤C. Suppose a−m≥4 and E=(a−1)(k−1)−(p−1)≥0. Set N=C−p. Assume N≥3k and

    1/3 ≤ e/k ≤ 2/3.

Then after the genuine own-cycle full stages and the exterior single-column-annihilator stages, one can attain exact expected rank min(q k,N e) on the exterior residuals alone, for every number q≥0 of additional radial probes supported only on unowned last columns. This yields exact row-independent mixed probes up to q_base+floor(Ne/k), with q_base and own residual D as in the preceding mixed theorem. The missing own-residual correction at larger q remains explicit in §7. No global arbitrary AOP assertion.

## 1. Actual physical diagonal output planes are available

Fix H_A⊂A* spanned by first m coordinate covectors, and A0=Ann H_A, dim a−m≥4. Choose true independent shared A probe vectors x^1,x^2 in A0 with nonzero component along a fixed a'_0 basis covector. Use p=mk+ρ original owner marks with distinct independent last factors. The physical pivot witness of the primal Plücker construction applies: mk pivots (i,t) have y_(i,t)=b_t; x_(i,t)=a_i if i<m and x_(m,t)=a_m−w_t, w_t∈A0 free. The extra ρ owners have x'_u=a_m and y'_u rows of a rank-ρ matrix Y, with kernel K of dimension e. All are actual pure points. The H_A evaluation pivot is identity. Given a complementary covector ℓ, literal quotient map is Y diag(ℓ(w_t)), and the actual residual output plane in an unowned column after w=a−m−1 probes on Ann(H_A+<ℓ>) is

    L(ℓ)=diag(1/ℓ(w_t)) K,

if every denominator nonzero. It has exact dimension e, and evaluation at x^α is ℓ(x^α) times its parameter v∈L. True exterior probe C coefficients can be divided by that nonzero scalar to realize arbitrary u_j weights. In particular one shared probe A vector suffices here.

Pick four basis directions a'_0,...,a'_3 in A0. Set

    w_t=a'_0+Σ_{α=1}^3 σ_(α,t) a'_α,
    ℓ_j=a'_0*+ε Σ_{α=1}^3 d_(α,j) a'_α*.

Then scalar ℓ_j(w_t)=1+ε Σ_α d_(α,j) σ_(α,t), all denominators and test evals nonzero for sufficiently small finite ε. The coefficients d_(α,j) and σ_(α,t) are independent physical parameters. K arbitrary (choose Y with its kernel); no relation to the shared u_j weights is imposed. All ranks below are nonzero-minor statements at finite parameters, then nonempty opens in the original own tuple with fixed chart/probe choices. This permits actual intersection with the earlier true own-cycle and own rank opens; we do not require this coordinate pivot witness itself to have generic own ranks.

## 2. Exact reduction of the exterior kernel to a diagonal-commutator moment map

For 0<q<N, choose actual exterior weight matrix U of size q×N, full row rank. Write d=N−q, G⊂C^N=ker U with dimension d; use a basis G_0 and complementary coordinates R_0. Let K_0 denote a k×e basis matrix of K, rows k_t. Exterior coefficient variables form V∈C^(N×e). Writing D_t=I+ε Σ_α σ_(α,t) D_α, with D_α=diag(d_(α,j)), the original exterior kernel equations are EXACTLY

    U D_t^(-1) V k_t^T=0 for all t,
equivalently
    V k_t^T ∈ D_t G.

Use fixed linear coordinates along G and complement. In these coordinates D_t|G has upper block I+ε A_t and lower block ε M_t, where M_t=Σ_α σ_(α,t) M_α, M_α=π_G D_α|G. Substitute V=G_0 X+R_0 ε Z (invertible rescaling for ε≠0), with X d×e, Z q×e. For small ε (all upper blocks invertible), original equations become exactly

    Z k_t^T = M_t (I+ε A_t)^(-1) X k_t^T.

Let P be k×ρ basis matrix of ker K_0^T. The variable Z is uniquely determined if the right-hand matrix of q×k column evaluations annihilates P. Thus the true exterior kernel dimension equals kernel dimension on X of this exact reduced map. At ε=0 its limit is

    X ↦ Σ_{α=1}^3 M_α X N_α,
    N_α = K_0^T diag(σ_α) P.                     (M)

If limit (M) attains rank min(d e,qρ), its nonzero minor persists at finite ε and gives original exterior kernel at most max(0,d e−qρ)=max(0,Ne−qk). Parameter count supplies opposite inequality, proving expected exterior rank. No protected equations at ε=0 assumed actual unless derived through ε≠0 chart.

Crucially both triples of matrices in (M) have **literal diagonal commutator** freedom. Choose G chart G_0=[I_d;J] in C^d⊕C^q, R_0=[0;I_q], U=[−J,I_q], J arbitrary q×d. Then

    M_α = diag(b_α) J−J diag(a_α),

where a,b are the freely chosen entries of diagonal D_α on source/target coordinate rows. Independently choose P=[I_ρ;J'] in C^ρ⊕C^e, K_0^T=[−J',I_e], J' arbitrary e×ρ, Y=P^T. Then

    N_α=diag(b'_α) J'−J' diag(a'_α),

from independent entries of σ_α, with P^T K_0=0 literally. The row-span model for X vectorized uses M_α⊗N_α^T. Neither triple is replaced by independent arbitrary matrices: only the next explicit commutator construction is used.

## 3. Canonical two-pencil and clean third endpoint relay as actual commutator limits

For any tall size v×u, v>u, split u into T=v−u balanced nonnegative chain lengths p_j (sum u), each with p_j source coordinates and p_j+1 target coordinates. The canonical pair has M1 source index j→target same j, M2→target j+1 (coefficient1). They are literal diagonal commutators: for each chain set diagonal node coordinate pairs b_1=(0,0), a_j=b_j−(δ,0), b_(j+1)=a_j+(0,δ), δ nonzero. J matrix entries on these path edges are 1/δ, all other entries initially zero. Thus differences of first/second diagonal coordinate on those entries give exactly the two canonical maps. p=0 has only a target coordinate and no path. Square dimensions may use M1 identity, M2 zero (J identity and appropriate constant differences).

When a third relay is desired between distinct chains, give all source and target nodes of each chain the SAME third diagonal value c_chain, distinct between chains. This makes the third commutator identically zero on ALL internal path entries, even though J entries grow as δ→0. For each desired cross relay edge from a source of one chain to a target of another, set the corresponding J entry to its prescribed relay coefficient divided by the nonzero difference c_target−c_source. The third commutator now equals the prescribed cross relay EXACTLY, with no other columns. The first two commutators on these additional cross edges have coefficients O(δ), since all first/second node coordinates are O(δ). Hence their limit remains the canonical pair, while third is the clean relay. This avoids any impossible cyclic coordinate-equality condition; finite δ preserves maximal rank of the limiting triple. For one chain there is no cross relay, and none is needed in the mixed-case use below. For a wide matrix use the transpose construction: transpose of a diagonal commutator is, after swapping source/target diagonal roles and reversing the common J sign, again a diagonal commutator. Hence can realize both left/right canonical triples independently in (M), including transposing the whole map.

## 4. Exact tensor product rank of canonical pair plus clean relay

Use the previously audited mechanical endpoint relay (AOP-2-A2-LinkedRaw-CanonicalTwoPencil-MechanicalEndpointRelay-AllReciprocalMomentRanks.md, and its linked generic-high patch covering k0=1). We give the needed rank property and boundary details. Tall right chains length p, wide left chains length s, baseline on one cell x_(i,j) (i=1..s+1,j=1..p) and y_(i,j) (i=1..s,j=1..p+1) is

    y_(i,j)=x_(i,j)+x_(i+1,j−1),

out-of-range entries zero. It splits into i+j diagonals, each ordinary bidiagonal path, giving exact kernel max(p−s,0), coker max(s−p,0), also if one chain length0. Thus if the two balanced length sets are ordered (all p≥all s, or all p≤all s), the baseline is already rank max. Only a genuine mixed sign case requires both sets equal to the same adjacent types {r0,r0+1}; for the next clean relay assume r0≥1. Both chain families then have at least two chains.

Order the two families by mechanical binary circular words (balanced floor-increment words of their respective long-chain fractions). Select wide source indices i=2 in a short chain, 3 in a long chain; select tall source j=p in short, p−1 in long. Send wide selected source to first target of its successor chain; tall selected source to last target of its successor chain. This prescribes one literal cross-edge each in the two maps, available as clean third commutator limits by §3. Multiply their tensor product by small nonzero η. Four cell types have exact diagonal responses (see preceding audited relay):
- short wide, long tall: selected source lies on the free diagonal p+1 and is an independent variable; incoming (first wide output,last tall output) on p+2 does not constrain it.
- equal short and equal long: square diagonal p+2 is invertible; selected source is ± incoming scalar (nonzero coefficient).
- long wide, short tall: incoming p+2 lies on one alternating coker relation with nonzero coefficient; selected source lies on p+3 and is zero.
For r0=1, the short-short cell has p=s=1 and selected x_(2,1) equals incoming y_(1,2); long-long p=s=2 selected x_(3,1) is negative incoming y_(1,3); surplus s=1,p=2 free x_(2,1) is on diagonal3 while incoming y_(1,3) on4; deficit s=2,p=1 selected x_(3,1) on4 is zero, incoming on3 has alternating coker. Thus all endpoint formulas remain valid.

The product permutation sends each cell to its successor in both chain indices. On each cycle, equal cells propagate ±η, surplus source free, deficit kills incoming and sends zero. All-equal cycles inject for 0<|η|<1. A surplus-to-next-deficit mismatch arc imposes exactly one independent zero on its free source, and no other constraints except these. For mechanical words, sums on any consecutive interval lie between floors and ceilings of length times their respective long fractions. If tall long fraction≥wide long fraction, interval difference is always≥−1; hence no two deficits can be consecutive mismatches without a surplus, so each deficit has a distinct preceding surplus and all coker eliminated. Reverse inequality kills every surplus for column-full sign. Total kernel exactly max(0, difference of total source and target dimensions). This is exact maximal rank of Σ M_α⊗B_α on the clean triple. By §3, finite δ commutators give the same nonzero minor. No uncontrollable complement columns: the third commutators are exactly those cross edges.

## 5. Critical exterior q under central ratio and N≥3k

At q_-^ext=floor(Ne/k), q_+^ext=ceil(Ne/k), want map d×e→q×ρ. For interior 1/2<e/k<2/3, because e/k is rational with denominator dividing k, distance to endpoints is at least 1/(3k) (at lower endpoint at least 1/(2k)). Thus N≥3k implies both critical q satisfy 1/2≤q/N≤2/3, i.e. 1≤q/d≤2, while 1≤e/ρ≤2. Tall M q×d and tall N e×ρ (wide N^T) have balanced lengths at least1 whenever strictly tall. If either square, a single identity factor and maximal-rank other map proves full minimum rank. If not square, either their balanced length types are ordered, or common adjacent types with min≥1; §4 applies. If 1/3<e/k<1/2, transpose the whole moment map (rank unchanged) and the same argument on complementary ratios applies. At e/k=1/2, N side moment map square, so single-term rank max for either q. At e/k=2/3, tall N ratio2 gives all input chain lengths1; q/d may straddle ratio2 by rounding but its balanced lengths either all≥1 or all≤1, never mixed with fixed length1. Baseline ordered therefore enough (length0 allowed). The 1/3 boundary is transpose. q in these interior large-N cases is between1 and N−1. Thus both actual critical ext counts have full rank of (M), by true commutator witness. Finite δ,η,ε then give actual exterior rank via §2. Taking subset of lower independent witness and adding probes after upper full witness give exact rank for every q, including q=0 and q≥N.

## 6. Joint genericity with full earlier stages and exact lower improvement

The resulting physical exterior rank theorem has a finite actual pivot original-owner witness with specified H_A, ℓ_j, U, and individual earlier exterior-annihilator probes. Every denominator, original pivot block, residual e dimensions and desired rank minor is nonzero there (after finite parameter choices). This is a nonempty open in the original owner factors, with the chosen chart/probe parameters fixed. The earlier own rank and own full-cycle ranks (using separate cycle-x factors) are nonempty opens in the common physical product and thus can be imposed jointly on a generic actual tuple. This does not require the special pivot witness itself to be own-generic. All exterior probes involve only unowned last coordinates, so the earlier own residual D stays a direct direct summand throughout. Combining yields true residual dimension

    D + max(0,Ne−qk)

after q_base+q actual probes, for every q≥0. The statement is an actual achievable conormal dimension in that separated-support construction; when q≤floor(Ne/k), it equals expected global mixed room (nonnegative), hence proves exact row-independence up to that many probes. When q>floor(Ne/k), the number is an upper bound on unrestricted generic conormal (which may be smaller), not claimed exact in mixed global scope.

## 7. Remaining genuine obligation: own residual at the final critical q

The full local critical q_f is floor/ceil((D+Ne)/k), not merely ext critical. If D=0 they coincide and all-q local rank follows. In general the actual own image S of dimension D must be consumed inside the exterior moment coker. Including S in the exact kernel elimination changes the limiting model: at leading scaling, after eliminating the Y-component, an additional S projection against P=ker K_0^T enters Σ M_α X N_α. Full exterior rank alone says nothing about that joint image. Nor may one independently choose S or P on unrelated plane tuples. The preceding actual generic-rank and commutator arguments do NOT establish this joint completion. The rank lower improvement in §6 is the precise accepted scope of this candidate.
