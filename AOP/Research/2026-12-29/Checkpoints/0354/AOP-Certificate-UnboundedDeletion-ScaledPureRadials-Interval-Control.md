# Unbounded deletion count: scaled actual pure radials realize arbitrary split thresholds

This removes the fixed half-slot bound on the deletion count R from the previous cyclic-control mixed proofs. One deficient transport slot suffices for arbitrarily many split boundaries: the TRUE old pure radial labels are chosen with different scalar magnitudes in the physical paired factor, and their exact dual deletion equations have the needed split limits after legitimate row scalings. This yields actual local perfect ranks for denominator-unbounded rational density intervals of fixed even physical cores, rather than only bounded-numerator sequences.

## 1. Exact theorem

Let W be an even physical core with selected paired factor 2u, remaining nontrivial factor projective dimension sum v≥1, M even, w=2u−1+v, C=w−1≥1. Choose selected half count q' with u+v≤q'≤M/2, using the genuine additive star-retaining support of AOP-Certificate-BoundedDeletion-Control-AnyRatioWidth-SelectedHalfOutside-Addendum.md. Select the half order with owner E0 the coordinate base and last half word differing in a lower digit. Thus every W neighbor of this coordinate owner retained, e_(q'−1) NOT such a neighbor. (An alternate full-half rotation removing the E1 neighbor is stated below.)

Choose integers
   R≥2, n≥R+2, gcd(n,R)=1,
   0≤J≤M−2q',    H_0=(q'−1)n−R≥C,
   P=(M−q'−J)n+R.
Assume the exact perfect mixed count Q=(q'+J)m−(R m+C)/n integer and positive. Put r_0=n+C, d=(R m+r_0)/n integer, and assume d≥8R(r_0+C+2) (sufficient large-m gate). Since n>R, this ensures 0<d<m. Then the actual one-owner mixed span with P−1 external B fibers and Q−1 external A fibers is FULL. There is NO bound R≤q'−1. We first prove J=0 and then apply genuine outside filling.

If the selected physical half order additionally makes E1 NOT a W neighbor of the coordinate owner E0, the width gate relaxes to n>R, n≥3 (same gcd). For FULL half support, such an order always exists if the half product has at least two nontrivial physical digit factors: use full mixed-radix order with a lower digit first, then rotate so E0 is old index (dimension of first digit)−1. Its predecessor differs only in that lower digit, so opposite predecessor e_(q'−1) is not a W neighbor; its successor carries into the next DIFFERENT physical factor, hence differs in two physical factors and E1 is not a neighbor. The full half contains all owner star words. Genuine pure Fourier moments remain valid after cyclic rotation since exponents shift by common scalar modulo q'.

Thus, for a fixed even W and selected support, the local theorem covers every reduced rational fractional part R/n strictly between 0 and 1 except possibly R=n−1 in the general-base order (R=1 already supplied by the earlier single-deletion proof). The full-half alternate order above covers ALL reduced fractional parts in (0,1). This is a literal fixed-core denominator-unbounded interval of actual local perfect ranks at P/n=M−q'−J+R/n, with the stated physical support and count conditions. Pure parent affine adjacent consumption needs the separate exact arithmetic gates in the abstract one-missing-cell transfer; no arbitrary pure integer aspect conclusion is asserted.

## 2. Same graph, arbitrary many physical radial deletions, actual owner tangent

Use the q'-slot selected half T cyclic graph and D the diagonalizable q'-th root of the forward A cycle K_A, as in AOP-Certificate-Central-SingleDeletion-RootOfCycle-AllWidth-Addendum.md. Thus D eigenvalues exp(2π i j/(n q')), D^{q'} a_t=a_(t+1 mod n), and coefficients of D^ℓ a0 for nonzero integer ℓ with |ℓ|<q' are explicit nonzero finite Fourier geometric sums. Adjacent such powers have coefficient-row ratios injective (fractional-linear in distinct n-th roots). D^{-1}a0 has every coordinate nonzero. For any rotated full order, pure moments remain valid.

Kill outside coordinate W words tensored with A. The q'n genuine graph radials give exact active quotient E_z A with e_z a↦E_(z+1)D a. Choose coordinate old radial E0 a0 as the true owner. Choose internal times L_i=floor(i n/R), i=1,...,R−1, distinct, strictly between 0 and n. Add R−1 further actual pure old radials
   (E0+λ_i e0) ⊗ a_(L_i),
where λ_i≠0 will be explicit scale parameters. Modulo graph each is E0 a_(L_i)+λ_i E1 D a_(L_i); these and owner radial E0 a0 are independent because their E0 components are distinct A basis vectors. Their number plus (M−q')n old graph/outside radials is exactly P for J=0.

The additional deletions preserve true owner residual rank n+C: old owner A-arm E0 A minus radial and W-arm neighbors E_z a0, E_(z+1)D a0 (z+1≠0) were independent as proved earlier. Any combination of the other deleted radials in their span would have E1 component in span(a0,D a0). But the E1 components are nonzero λ_i D a_(L_i), and a linear combination of these can be in span(a0,D a0) only if its preimage lies in span(D^{-1}a0,a0). D^{-1}a0 has every coordinate nonzero, whereas the distinct indices L_i exclude 0 and at least one other index (R<n). Thus their span intersects span(D^{-1}a0,a0) trivially. All λ_i nonzero. Hence the owner tangent remains independent modulo all old radial directions. It has exactly the physical scalar puncture equations described below. Even if E1 is a W neighbor this argument holds.

## 3. One deficient transport slot and exact recurrence

For J=0 the external A-fiber count is α=q' m−d. Use m true edge-type external A fibers per full slot z≥1, and m−d in deficient slot z0. As in the earlier control proofs, these are genuine W labels E_z+μ e_z using B eigenvectors of transport operators. First allow arbitrary invertible transports on fixed B,L0 as an intermediate rank-minor specialization, then perturb to simple eigenvalues and choose eigenbasis columns to obtain genuine pure labels. This does not replace the owner or extra deleted radials by arbitrary vectors.

Write f_z:A→B^* the dual annihilator on active quotient, before factoring owner residual and deleted rows. At full slots f_z(a)+T_z^* f_(z+1)(D a)=0. Let R_z=T_z^*...T_(q'−1)^*, R_(q')=I. Then f_z(a)=(-1)^(q'−z) R_z f_0(D^(q'−z)a) for z≥1. At slot0 the same equation holds modulo K=ann L0, extending T0 to invertible M0 on B preserving L0. Choose B^* coordinate shift S by d cyclically modulo m, K' first d-coordinate span, K=S^{-1}K' (last d coordinates). Set
   R_1=(-1)^q' (M0^*)^{-1} S^{-1},
and freely choose all other suffix maps invertible as needed. Set F_t=f_0(a_t). The deficient equation is precisely the exact recurrence
   F0=Fn=0, F_(t+1)=S F_t+U_t, U_t∈K'.
F0=0 is the deleted coordinate owner radial (a_n=a0). This recurrence holds for every nonzero scale parameter below, with no A-index permutation coprimality issue.

The actual added deletion (E0+λ_i e0) a_(L_i) imposes
   F_(L_i)+λ_i f_1(D a_(L_i))=0.
By the displayed suffix choice, f_1(D a_t)=−(M0^*)^{-1}S^{-1}F_(t+1), so its EXACT equivalent equation is
   M0^* F_(L_i) = λ_i S^{-1} F_(L_i+1).
This equation is from a true old pure radial, not an assumed arbitrary split.

## 4. Arbitrary integer split thresholds via controlled scales

Choose f_i token dimensions as follows. The segment lengths ℓ_i=L_i−L_(i−1), L0=0, L_R=n, are ≥1, last ℓ_R≥2. Every nonfinal stream needs ℓ_i A detectors, final needs ℓ_R−1. There are C+1 additional W detectors.

The e0 true neighbor at slot1 ALWAYS receives one first-stream extra detector. For each full slot z≥2 with BOTH W-neighbor outputs, allocate one extra detector to first stream and one to last; if only one output allocate it to last. If E1 W neighbor is absent, this specifies all W extras. If E1 W neighbor present, allocate its extra detector to the specific internal segment i_* with frac(i_* n/R)=1/R (unique by coprimality). Let f_i be its A detector count plus allocated W extras. Thus all f_i≥1, Σ f_i=n+C=r_0. (The E1 allocation is omitted if absent.)

Define integer time-associated thresholds
   D_i=i m+Σ_(a≤i) f_a−L_i d, i=1,...,R−1.
Writing m=(n d−r_0)/R, these equal
   θ_i d+Σ_(a≤i) f_a−i r_0/R, θ_i=frac(i n/R).
The non-leading term has absolute value≤r_0. The fractions θ_i permute 1/R,...,(R−1)/R. Hence with the large d gate the D_i are all distinct in (0,d), sorted by θ_i, and mutually and endpoint separated by more than 2r_0+1. Sort as Δ_j, j=1,...,R−1, Δ0=0,Δ_R=d. Partition K'=first d coords into R blocks ordered from the LAST coordinates backwards, block g=0,...,R−1 consisting of indices d−Δ_(g+1),...,d−Δ_g−1. Their shifted images in K=S^{-1}K' are tail control blocks of the same sizes.

Use small real parameter ε>0. Choose M0^* block diagonal on these R blocks of K and its coordinate complement. On block g of K set M0^*=ε^{-2g} L_g, with L_g any fixed invertible map within that block; on complement use fixed invertible L_c (scale1). Thus M0^* preserves K, and M0 preserves L0 for every ε>0. For deletion i with threshold D_i=Δ_j set λ_i=ε^{-(2j−1)} (actual pure label with finite nonzero coefficient for every ε>0).

Normalize the exact deletion equations separately in each coordinate block. If g<j, its scale ε^{-2g} is smaller than λ_i, so divide by λ_i; the limit as ε→0 is S^{-1}F_(L_i+1)=0 on that block. If g≥j, divide by ε^{-2g} and multiply by L_g^{-1}; the limit is F_(L_i)=0 there. In the complement of K, divide by λ_i (λ_i→∞), giving S^{-1}F_next=0; the recurrence has no control there, so this is also F_t=0. These are legitimate invertible row operations for every finite ε. All normalized equations have finite limit. Therefore the LIMIT deletion condition is EXACTLY
   F_(L_i) = −S^{-1}(last D_i coordinates of U_(L_i)),
and F_(L_i+1) is the complementary first d−D_i control coordinates. This is precisely the arbitrary threshold split of the earlier multi-stream proof, now with no bound on number of thresholds versus W slots.

The arithmetic proof of that source applies unchanged: in segment i the controls occupy consecutive coordinate length ℓ_i d−D_(i−1)=m+f_i−D_i (D0=0). A nonfinal segment must end in last D_i rows, hence yields an initial token V_i in the last f_i coordinates of its allowed initial prefix, all intermediate controls zero. Final segment wraps exactly f_R and yields independent last token with final cancelling control. Thus every limiting annihilator is determined by exactly r_0 token coordinates. Its F_t states are S^(s−1)V_i within stream i, with disjoint coordinate supports across all states. Each internal final state lies in the first f_i coordinates of the corresponding shifted tail threshold block, and the last stream final state lies in the first f_R coords of the remaining tail block. In particular each K block contains at least one A-output state support, and S^{-1}F1 (=S^{-1}V1) lies in the LAST f1 coords of first (smallest scale) K block. The ordinary and shifted state-block disjointness is exactly the earlier split proof, which depends only on the threshold gaps, not the number of physical transport slots.

## 5. Actual owner detectors in the scaled limit

At z0 the A-arm outputs F_t(b0)=0 for t1..n−1 have disjoint state supports. Select b0 to impose ℓ_i different coordinate detector forms on V_i in every nonfinal stream and ℓ_R−1 in final stream. Thus exactly the allocated W-extra detectors remain. At every K block some final state support receives a nonzero detector, so b0 has nonzero restriction to each such coordinate block. Also choose a nonzero restriction to complement of K without altering assigned forms if needed: the complement length m−d is much larger than r_0 under n>R and the large d gate, while state supports in any initial d block sum at most r_0 (and if complement includes further blocks the same disjoint offset bound holds). Hence unused complement coordinates are available; or an already nonzero assigned detector there suffices.

For z≥2, full suffix maps R_z are freely selectable INDEPENDENT of the varying M0. A W-neighbor output at such slot evaluates F applied to D^(q'−z)a0 or D^(q'−z+1)a0 via b_z=R_z^vee b0 (nonzero); these are adjacent positive powers strictly between 0 and q'. Their coefficient ratios injective on distinct time indices. At each such slot use its first-stream state F1 and its last-stream ordinary state at t=L_(R−1)+1≤n−1 (distinct). If two W outputs choose one unused first-stream detector and one unused last-stream detector; the corresponding two output rows are an invertible 2×2 mixture of these, by the Fourier ratio property. If only one, choose one unused last-stream detector at the last time (nonzero coefficient). Independent disjoint state blocks permit precisely these choices of b_z; set other output components zero. Choose R_z invertible realizing the b_z transpose image of b0. All these choices are fixed, not ε-dependent.

At z1 the constrained suffix gives outputs via
   b0'(ε)=M0(ε)^{-1} b0
on shifted state blocks S^{-1}F_t, using D^(q'−1)a0 for E1 neighbor if present, and D^{q'}a0=a1 for e0 neighbor. On K block g, b0'(ε) equals ε^{2g} times freely chosen nonzero block vector (choose L_g invertible mapping the desired restriction to that of b0). On complement it is a freely chosen nonzero fixed vector via L_c. Therefore b0'(ε) has finite limit, zero on all K groups g≥1, arbitrary on smallest scale group g0 and on complement. Mandatory e0 output evaluates S^{-1}F1=S^{-1}V1 in first scale group g0. Choose this block's limit restriction to give exactly its assigned unused detector, making that output nonzero on V1 as required.

If E1 is NOT a W neighbor no other z1 output is required; choose any unused nonzero complement entries. This proves the relaxed n>R case.

If E1 IS a W neighbor, we required n≥R+2 and allocated its extra detector to stream i_* of smallest threshold (θ=1/R). Its final state F_(L_i*) occupies the FIRST f_i* coordinates of the tail beginning m−D_i*. Since
   m−d=((n−R)d−r_0)/R ≥ (2d−r_0)/R,
while D_i*≤d/R+r_0, the large d gate gives m−d>D_i*. Also D_i*>f_i*. Thus its shifted support S^{-1}F_(L_i*) is entirely in the complement [0,m−d) (ordinary nonwrapped shift). This provides a freely selectable independent detector via the complement part of b0' limit. In the E1 output, the coefficient of this time in D^(q'−1)a0 is nonzero. Choose that block restriction to give the allocated V_i* detector, set other complement-state restrictions zero (unused complement entries can keep total vector nonzero if needed). The g0 part may give a multiple of the first mandatory detector because it is chosen only on S^{-1}F1; all other tail groups vanish. Distinct shifted state supports ensure no other state uses those coordinates. Thus the two z1 outputs are triangular: e0 first detector, and E1 its chosen additional detector plus a multiple of first. If i_* happens to be first stream, f1 included BOTH extras and the two shifted state blocks are disjoint; their coordinate detectors are distinct. This proves all desired outputs at z1.

All W-neighbor outputs have now consumed exactly the designated extra detectors. Together with the A outputs, they force every coordinate of the r_0 limiting tokens zero. The normalized limiting system has no annihilator.

## 6. Return to actual finite parameters and outside fill

The reduced dual recurrence, normalized deletion equations, and scalar owner equations above are an exact equivalent system for every ε>0. Their matrices all have finite limits: the full suffixes R_z≥2 fixed, R1 via the inverse M0^* yields the explicitly finite b0'(ε) on z1 output; the deletion equations were scaled by legitimate invertible row operations at finite ε. We proved their limit full column rank. Hence a nonzero maximal minor persists for some sufficiently small finite ε>0. At that finite value all TRUE extra radial labels E0+λ_i e0 are finite nonzero pure physical vectors, and all transport operators invertible. The full-rank packet conclusion is now for this exact fixed genuine graph and deleted radials. Perturb the transport matrices on fixed L0 and full B to their dense simple-eigenvalue loci while retaining the full-rank minor; change input bases to eigenbases, making the packet labels actual pure W vectors E_z+μ e_z with actual B eigenvectors. No limiting or arbitrary transport matrix is counted as the resulting physical witness.

This proves the active J=0 perfect theorem for arbitrary R<n in the stated gates. For J>0 remove J outside W coordinates' old radial kills (as a pure coordinate subspace); old marks still independent modulo that removed outside space. Fill it by Jm genuine external A fibers for each removed W word and B basis direction. This leaves the same active graph/owner/packet and the required active external count Q−1−Jm. Restore outside coordinates for full actual mixed perfect rank.

The abstract one-missing-cell pure adjacent-critical transfer may consume these local perfect states under its exact k=n,p=P, gcd arithmetic and n≥C natural gates. In particular this is a denominator-unbounded local density interval (for fixed q',J) rather than only bounded deletion counts, supplying many new genuine pure affine aspect ratios. At n=R+1 and E1 neighbor present we did not prove the additional z1 detector; no such local theorem is claimed. No arbitrary odd cores, arbitrary pure pairs (a,b), or global AOP/Lean conclusion is asserted.
