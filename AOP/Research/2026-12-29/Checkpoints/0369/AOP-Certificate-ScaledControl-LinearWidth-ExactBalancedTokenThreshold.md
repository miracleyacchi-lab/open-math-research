# Improved linear-width split-control gate (perfect and two-cell joint A-arm offsets)

Mathematical proof addendum to the actual scaled-deletion and parity-free rectangle/forest owner constructions. It replaces their deliberately crude d≥8R(n+C+...) bound by a threshold linear in n and R for fixed physical core. It does NOT replace the physical graph, owner or support assumptions. This is not new Lean work or an arbitrary pure lattice theorem.

## 1. Exact setting

Use the actual graph and all its physical hypotheses in AOP-Certificate-ParityFree-RectangleForest-CycleControl-EntireBalancedDensityBand.md (immutable Git checkpoint 0363, commit ca1da5ab2adb9a504370a34e5dc08a5ca3e0dcc3). In particular let n>R≥1, gcd(n,R)=1, n−R≥w, where w is the sum of the physical core projective factor dimensions and C=w−1≥1. All true owner-neighbor words and their graph images are retained as in that source; no projection that drops an owner direction is introduced.

For the active root count s and optional outside shift J, the old inclusive W×A radial count is P=(M−s−J)n+R. The actual dual transport family of that proof gives, after the old owner radial E0 a0 and the rooted edge quotient, the recurrence

    F_0=F_n=0,
    F_(t+1)=S F_t+U_t,  U_t∈K'=[0,d),
    S = cyclic coordinate shift by d on the m B-dual coordinates,
    K=S^(-1)K'=[m−d,m).

The R−1 genuine extra deleted radial labels are (E0+λ_i E1)⊗a_(L_i), L_i=floor(i n/R), giving the exact equations

    M0^* F_(L_i) = λ_i S^(-1)F_(L_i+1).

The source uses an invertible M0 preserving ann(K), scales its K-blocks by powers of a positive parameter ρ, and chooses finite nonzero λ_i accordingly. All these genuine equations, row normalization, transport diagonalization and physical pure labels remain unchanged. We optimize only the integer state/control thresholds and verify the complete finite limit rank argument under the smaller widths.

Put L_0=0,L_R=n, ℓ_i=L_i−L_(i−1), ℓ_max=ceil(n/R). Every ℓ_i≥1, ℓ_R=ℓ_max≥2. The internal cut times are distinct. The nonzero ordinary endpoint states of stream i occur at t=L_(i−1)+1,…,L_i for i<R, and at t=L_(R−1)+1,…,n−1 for the last stream.

For perfect one-owner mixed counts use d=(Rm+n+C)/n positive integer. For a true lower present-owner cell with additional slack ε≥0 use d=(Rm+n+C+ε)/n; for a missing zero-owner cell with slack δ≥0 use d=(Rm+δ)/n. These are the exact inclusive/external counts of the previous proofs, with external A-fiber count (s+J)m−d; the Jm outside coordinate fibers restore the active quotient. In the joint one-A-arm result require ε+δ≤n−1. We allow δ not just C, but all count/physical-graph and source joint-cell hypotheses must hold for each literal cell. The local missing cell shares the same genuine W×A old labels. Negative slack is not inferred.

## 2. A balanced placement of the residual tokens

For the perfect present-owner cell, there are exactly n+C=n−1+w token coordinates: one detector per owner A-direction time 1,…,n−1, plus w physical W-direction detectors. Allocate the W detectors to their actual stream indices exactly as before (one mandatory root1 detector at F1, the other root1 detectors at designated ordinary states F_j, and the other root detectors at their designated F_(j+1)). Thus the token count f_i of a stream equals its number of owner A times plus its assigned W detectors; f_i≥1, Σ f_i=n+C. For i<R the prefix has the exact form

    Σ_(a≤i) f_a = L_i + W_i,  0≤W_i≤w.

In particular f_i≤ℓ_max+w, not n+C.

For a present lower cell with ε further residual token coordinates and a missing zero-owner cell with δ residual token coordinates, choose disjoint subsets of the n−1 ordinary nonzero state times, of sizes ε and δ. We can additionally make both subsets balanced in every prefix as follows. Let N=n−1, u=ε+δ≤N. If u=0 the subsets are empty. Otherwise first choose occupied times by the increments of floor(t u/N), t=1,…,N. Among the occupied times in increasing order, choose the missing-cell times by increments of floor(j δ/u), j=1,…,u; assign the remaining occupied times to the present-cell residual. Thus all subsets are exact integral, disjoint, and have the prescribed counts. For every t, each subset's occupancy through t differs from its own count times t/N by at most 2; this follows by substituting the floor for occupation into the second floor, whose proportional coefficient is at most 1. At t=L_i, i<R,

    |L_i/(n−1) − i/R| = |i/R − frac(i n/R)|/(n−1) ≤ 1/(n−1).

Hence if E_i and Z_i count respectively the two subsets in the prefix through L_i, then

    |E_i−i ε/R|≤3, |Z_i−i δ/R|≤3.

Add one unused present-cell token coordinate for each residual time of that cell, in the stream containing it. Allocate one missing-cell token coordinate per its residual time. Present stream counts now f_i≤2ℓ_max+w, total n+C+ε, and f_i≥1. Missing stream counts f_i≤ℓ_max, total δ; those counts are allowed to be zero. Every extra detector in the eventual shared A-arm has its own time globally disjoint between the two cells. Distinct token coordinates in a stream are chosen for all A, W and residual detectors assigned to it, even if their physical evaluation times coincide.

The same allocation covers a single zero-owner cell of δ≤n−1 with no present residual.

## 3. Reduced threshold estimate

Set f_sum=Σ f_i (one of n+C, n+C+ε, δ as above), so nd=Rm+f_sum. For internal i define the exact split threshold

    D_i=i m+Σ_(a≤i) f_a−L_i d.

Define D_0=D_R=0. The internal fractions θ_i=frac(i n/R) are a permutation of 1/R,…,(R−1)/R. For a present cell the exact formula is

    D_i = θ_i(d−1) + W_i − i C/R + (E_i−i ε/R).

This follows by substituting m=(nd−n−C−ε)/R and the prefix formula L_i+W_i+E_i. The error after θ_i(d−1) is in [−C−3,w+3], so its total possible variation is at most C+w+6=2w+5. In the perfect case ε=0 and the error variation is just C+w=2w−1. For a missing cell the exact expression is

    D_i=θ_i d+(Z_i−i δ/R),

whose error lies in [−3,3].

A uniform sufficient gate for both present and missing cells is therefore

    F=2 ceil(n/R)+w,
    d ≥ 1+R(F+2w+8).                                               (G)

For the perfect-only state one may use the sharper F=ceil(n/R)+w and d≥1+R(F+2w+1). Indeed, consecutive θ values differ by exactly 1/R, and the stated gate makes the corresponding D_i differences strictly greater than F, even after subtracting the maximum error variation. Each D_i is strictly greater than F, strictly smaller than d−F, and their order is exactly the order of θ_i. The endpoint statements follow by the same estimate with θ≥1/R and θ≤1−1/R; the absolute errors are bounded by w+3 (or max(C,w) in the perfect case). For R=1 no internal thresholds occur, and either gate directly gives d>f_1.

Also 0<d<m. In fact m−d=((n−R)d−f_sum)/R; using n−R≥w≥2, f_sum≤2n+C−1 and d from (G) gives a strictly positive numerator. For the perfect-only sharper bound f_sum=n+C and the same inequality follows immediately. Thus the cyclic shift and its two true control intervals are well-defined.

In terms of m this is O(n²/R+n w), not O(n²), for fixed physical core: since R ceil(n/R)≤n+R−1, (G) is d≤ a sufficient threshold of size 2n+(3w+10)R+1, and m=(nd−f_sum)/R. In particular for fractional part R/n bounded below by any fixed positive η, every sufficiently large compatible m≥O_{W,η}(n) meets the gate. We make no claim of constant m for all R, especially R small.

## 4. Split-control and exact state supports at this gate

Sort the D_i increasingly, partition K' and K by these thresholds from their last coordinates backwards as in the original scaled-deletion proof, and choose the same powers ρ^(−2g) and λ_i=ρ^(−(2j_i−1)). All M0^* coordinate blocks are invertible at finite ρ and M0^* preserves K. Exact row normalization yields precisely the old split conditions

    F_(L_i) lies in last D_i coordinates of B^*,
    F_(L_i+1) lies in first d−D_i coordinates of K'.

They are coupled by the boundary recurrence U_(L_i)∈K', so the last D_i part is cancelled while the replenishment is free in the complementary control prefix. To check that no old stronger threshold is hidden in stream analysis:

For nonfinal i, start at t=L_(i−1)+1 with independently free prefix of length d−D_(i−1) (D_0=0), followed by ℓ_i−1 whole d-coordinate control intervals. At its final state L_i these pieces are consecutive coordinate intervals of total length

    ℓ_i d−D_(i−1) = m+f_i−D_i ≤ m.

Indeed before final shift they have successive nonoverlapping powers of S; their total length is at most m because D_i>F≥f_i. There is no wrap at that endpoint. The final state must lie in last D_i coordinates. Its allowed intersection with the occupied interval is [m−D_i, m−D_i+f_i), exactly f_i coordinates, and those coordinates lie wholly in the last f_i positions of the first control prefix shifted forward ℓ_i−1 times, because d−D_(i−1)>F≥f_i. All subsequent ordinary controls therefore vanish. The stream is precisely the independent token
    V_i in [d−D_(i−1)−f_i, d−D_(i−1))
shifted to each of its states. The endpoint token interval is cancelled by the boundary control, as stated. If f_i=0 the stream is zero and all its controls vanish.

For the last stream the total length is m+f_R (D_R=0). Exactly the last f_R positions of the shifted initial prefix wrap to the first f_R control coordinates and are cancelled at F_n=0 by the final control; all other controls are zero. This uses f_R≤d−D_(R−1), ensured by the same gate, including R=1. The last stream has f_R independent token coordinates and its last ordinary state t=n−1 lies in [m−d,m−d+f_R).

In every stream, for the state at t=L_(i−1)+j (1≤j≤ℓ_i, omitting j=ℓ_R for the last stream), the exact unwrapped support interval is

    [j d−D_(i−1)−f_i, j d−D_(i−1)).

These state intervals are pairwise disjoint across all times and streams: each is contained in the d-block ending at j d, since D_(i−1)+f_i<d (or ≤d in the trivial uncut case); within the same d-block, distinct preceding thresholds have spacing >F≥f_i. Final stream times are included. Applying the same cyclic permutation S^(-1) preserves disjointness. Only segment-end states in the nonfinal streams and the last ordinary state of the final stream are in K; any earlier state has endpoint ≤m−d since its final state endpoint is ≤m. The nonfinal endpoint interval is the first f_i positions in its particular tail threshold block, because D_i−D_prev_sorted>F. The last ordinary endpoint uses the first f_R positions of the remaining tail block. The initial token V_1 shifted by S^(-1) is in the last f_1 coordinates of K, within the smallest scale block thanks to the endpoint threshold gap. These are all the state support properties used in the original forest detector proof. None requires gaps proportional to total f_sum.

## 5. True physical owner detector and joint-rank restoration

In a present cell choose b0 so each owner A-row F_t(b0) kills one distinct designated token coordinate in that time's stream. Pairwise disjoint state supports permit these independent scalar choices. There is a nonzero restriction of b0 to every K split block: every such block contains a segment endpoint support, and its state has an A detector (ℓ_R≥2 ensures the last one). There is also a nonzero restriction to the complement of K: among n−1 states exactly R are these endpoints; n−R≥w≥2, so at least one ordinary state lies outside K and supplies an A detector. No extra unused complement coordinate estimate proportional to f_sum is necessary.

For the mandatory true F a0 owner W arm, the shifted first state S^(-1)F_1 is in smallest scale group0; choose the limit of b0'=M0^(-1)b0 there to read exactly its designated token detector. Each additional true owner neighbor mapped to F a_j at an ordinary noncut j≤n−2 evaluates −S^(-1)F_(j+1)(b0')=−F_j(b0') in the limit, since its U_j=0. Its state is outside K and disjoint from every other such state. Choose the freely selectable nonzero complement vector of the inverse-transpose limit to give exactly these assigned detector coordinates, or any nonzero restriction if no such W output exists. Both nonzero block restrictions of b0' are obtainable from b0 by invertible block maps of M0. All higher K scale groups vanish from b0' in the limit. For each other true root z≥2, its physical neighbor directions evaluate the assigned distinct states F_(j+1) by the independently selectable nonzero transpose image b_z of b0 under that full suffix transport. Choose b_z to read exactly its assigned W detectors; it is nonzero if any are assigned, otherwise arbitrary nonzero. Extend each suffix map invertibly. Thus all n+C owner detector coordinates are independent exactly as in the previous actual forest proof. For perfect counts all tokens are killed, giving full rank. For present lower counts exactly the specified ε residual coordinates remain, and for missing zero-owner counts all specified δ token coordinates remain.

The two-cell actual joint A-arm uses one physical W label E0 and an independently chosen B component b_new in each of the two actual B blocks. Its common A-velocity gives the dual equation

    F_t^present(b_new,present)+F_t^missing(b_new,missing)=0

for every t. Choose the two B components using their own disjoint state intervals so as to read exactly the assigned remaining token coordinate at its chosen time, and no others. By §2 the two residual time sets are disjoint. Consequently this combined actual equation kills every residual coordinate in both cells. This is a single genuine A-arm, not independent artificial A arms for its several block components. All other source joint-row arithmetic and outside fills stay unchanged.

The threshold order in each cell is identical (the order of the same θ_i), despite their different m,d and token assignments. The old actual pure deleted labels λ_i are therefore literally shared between both cells with a common small positive ρ. Exact finite row normalizations and nonzero limiting maximal minors imply a common finite ρ where the actual ranks hold, as previously: intersect the finite conditions, then perturb the transports to the simple-eigenvalue loci and use their actual pure edge eigenbasis labels. The physical W×A forest graph is unchanged. This finishes the exact improved gate for the actual forest proofs.

For the rescaled paired-half version of the earlier source, the same threshold/support argument also applies. In its E1-neighbor case one needs the shifted state of the smallest threshold to stay outside K, i.e. m−d>D_(i_*). With the original gate n≥R+2, this follows already from (n−R−1)d>f_sum+wR plus a fixed discrepancy allowance in the residual case; the new bounds are more than sufficient for the perfect case. The original Fourier and physical paired/unpaired detector constructions must still be checked in each such variant; the theorem explicitly proved here is the forest, not an unsupported enlargement of those physical gates.

## 6. Consequence and limits

For the same fixed W, reduced fractional part R/n≥η>0, and admitted forest density bands, the local one-owner perfect theorem requires only m≥O_{W,η}(n), and the true present+missing joint offset construction has the same asymptotic width bound. The generic many-owner B-partition lemma then costs O_{W,η}(K n), not O_{W,η}(K n²), in these bands. In particular at K=Θ(n) the sufficient B width is quadratic in n. This is an arithmetic and true mixed rank improvement, not a claim that arbitrary pure (a,b) satisfy the reduced-denominator/divisibility/row slack gates. For large R close to n the explicit forest n−R≥w still required; for small R the O(n²/R) term is real in this construction. The z>n shared W/B arm repair remains separate.

No numerical scans, new arbitrary subspaces or Lean assertions are used.