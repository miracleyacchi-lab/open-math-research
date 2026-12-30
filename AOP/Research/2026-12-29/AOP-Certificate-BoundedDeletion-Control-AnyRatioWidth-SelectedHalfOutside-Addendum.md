# Broader bounded-deletion control: n>R, selected half-star support, and outside-coordinate shifts

This strengthens AOP-Certificate-Central-OneOwner-Perfect-GeneralBoundedDeletion-MultiStream.md and the one-deletion control theorem. It removes n≥5R (only n>R and coprimality needed for R≥2), permits smaller selected physical half supports, and consumes the actual outside-coordinate reduction. It still restricts deletion count R below the number of selected half slots.

## 1. Exact theorem

Let W have an even physical factor of dimension 2u, other nontrivial factors with projective dimension sum v≥1, M=2u times their product, w=2u−1+v, C=w−1≥1. Choose selected half count q' with
   u+v ≤ q' ≤ M/2.
Choose integer R with 1≤R≤q'−1. If R≥2 require n>R and gcd(n,R)=1; if R=1 require n≥3. In both cases n≥3. Choose outside shift J with 0≤J≤M−2q'. Set
   P=(M−q'−J)n+R,
   H=(M−1)n−P=(q'+J−1)n−R.
Require the active H_0=(q'−1)n−R≥C and actual perfect count Q=(q'+J)m−(R m+C)/n positive integer. Put r_0=n+C and d=(R m+r_0)/n integer. For R=1 assume d≥2r_0; for R≥2 assume d≥8R(r_0+C+2) as before. Then the one-owner mixed span with P−1 external B fibers and Q−1 external A fibers is FULL.

The actual owner graph and packet below first use J=0, then outside filling supplies general J. For R≥2 the proof is exactly the earlier multi-stream control with the modified detector allocation described below. The pure one-missing adjacent-critical transfer applies whenever its additional arithmetic gates hold, with p=P, q=M n−P, natural density, n≥C and gcd(p,M)|C (since gcd(R,n)=1; for R=1 automatic). Thus genuinely nonperfect affine rational pure families now occur at many integer density bands p/n=M−q'−J+R/n. R/n may approach 1 in its bounded R<n range. No claim for arbitrary R≥q', irrational aspects, or every format.

## 2. Selected additive half support containing the coordinate owner's full star

The coordinate owner in the control proofs need NOT be a Fourier eigenmark. We choose actual E0 to be the UNROTATED base word of the selected half, and all its physical half-star words present. The only endpoint condition required for its true W tangent is that the LAST selected half word differ from that base in a lower physical digit, so that the opposite-half predecessor e_(q'−1) is not a Hamming neighbor. Private endpoint adjacency is not needed for this control packet (its labels are E_z+λe_z in each paired factor slot).

For any u+v≤q'≤w=2u−1+v, use the true half-coordinate base and ALL individual half-digit neighbors: the u−1 upper-digit neighbors have weights 1,...,u−1, the v lower-digit neighbors weights u,...,u+v−1 in distinct assigned order within lower factors. The star count is u+v and exponents consecutive 0,...,u+v−1. If q'>u+v, add q'−(u+v) actual simultaneous words using the last lower neighbor of weight u+v−1 together with successive upper neighbors of weights 1,2,...,q'−(u+v). This is possible since q'≤w implies at most u−1 extras. Their additive exponents are exactly the next consecutive ones. The last selected word has a nonzero lower digit, including if no extras (last lower neighbor). All star words present, weights assigned additively to physical factor coordinates, hence the genuine pure moment eigenvectors agree with the cyclic Fourier coefficients on the whole selected support.

For w≤q'≤M/2 use the actual interpolating additive half support from AOP-Certificate-General-H-FullHalfSupport-InterpolatingDigitWeights.md, but keep the original UNROTATED exponent order. Upper group0 contains every individual lower digit; each upper group contains its lower base, hence all upper single neighbors too. All groups have length≥2, so the last word has nonzero lower exponent. Thus it has an actual nonbase lower digit. Again additive physical moments project to the exact Fourier eigenvectors; no rotation needed.

With these selected halves E_z,e_z, use the same D q'-th root of the forward A cycle K_A (D eigenvalues exp(2πij/(n q'))). Kill all physical outside W words tensored with A basis. Then q'n genuine graph eigenmarks give active quotient E_z A, e_z a↦E_(z+1 mod q') D a. Total old radial count so far (M−2q')n+q'n=(M−q')n. Designate added true coordinate radial E0 a0 as owner. Every E-half W Hamming neighbor is selected, every e-half W neighbor also selected (same lower base, varying paired half), and e_(q'−1) is NOT a W neighbor because its lower word is nonbase. Thus the exact true A arm E0 A minus radial and W neighbor arms E_z a0/e_z→E_(z+1)D a0 are independent, just as in the earlier control proofs. No omitted outside W direction belongs to this coordinate owner's tangent. Any extra deletions at distinct nonzero slots E_j D^j a_t preserve this true owner rank by the same 3-geometric-sequence Vandermonde independence in the D eigenbasis. All outside kills and deletions are physical pure. With R total extra deletions, actual old count (M−q')n+R (J=0) and H_0 as above.

## 3. Remove the auxiliary n≥5R gate by different detector assignments

For R≥2, use the exact multi-stream proof of AOP-Certificate-Central-OneOwner-Perfect-GeneralBoundedDeletion-MultiStream.md with q_0 replaced by q'. The R deficient slots are z=0,...,R−1, at least one full slot remains. All extra deletions use distinct deficient nonzero slots. The transport construction, dual recurrence, exact threshold split, actual pure eigenbasis perturbation remain unchanged. Only the assignment of the r_0=n+C owner detectors is changed, as follows.

Let L_i=floor(i n/R), ℓ_i=L_i−L_(i−1), i=1,...,R. Because n>R and gcd(n,R)=1, every ℓ_i≥1 and ℓ_R=ceil(n/R)≥2. Let u_* be ONE (for the mandatory e0 neighbor output in slot z1) plus the number of slots z≥2 with BOTH actual W-neighbor outputs (an E-half neighbor at that slot and an e-half neighbor projected to that slot). Every slot has at most these two outputs. Thus 1≤u_*≤C+1. Allocate
   f_1=ℓ_1+u_*,
   f_i=ℓ_i for 2≤i<R,
   f_R=ℓ_R−1+C+1−u_*.
Their sum n+C=r_0, all positive (last at least ℓ_R−1). In each nonfinal segment the ℓ_i ordinary A outputs will consume ℓ_i detectors, and final segment ℓ_R−1; thus first and last streams retain u_* and C+1−u_* detector slots respectively. Other streams retain none.

The earlier integer threshold calculation now reads
   D_i=i m+Σ_(a≤i) f_a−L_i d=i m+L_i+u_*−L_i d
      =θ_i(d−1)+u_*−i C/R,
   θ_i=frac(i n/R), i<R.
These distinct fractions with denominators R give threshold gaps and endpoint gaps larger than 2r_0+1 under the SAME d≥8R(r_0+C+2) gate (error from θ_i d at most 2C+3, still much smaller). Sort thresholds, use the same control blocks and physical additional deletions. All exact split-state proofs apply: segment i has one initial token of f_i coordinates, every ordinary control zero except final cancellation and boundary transitions. Its state supports, and every intermediate G_(z,t) support, remain disjoint as proved in §4 of the earlier source. Availability of unused coordinates in shifted control blocks for transport compatibility is unchanged. This arithmetic proof required ℓ_i≥1, not ℓ_i≥5.

Now allocate owner outputs. Every A-arm output at z0,t=1,...,n−1 consumes a separate coordinate detector in its own stream, possible from disjoint state blocks. There are two always available DIFFERENT token streams for any slot:
- in deficient slot z≥1, first-stream token at G_(z,0)=S^{-1}V_1 and last-stream token at an ordinary last-segment time t=L_(R−1)+1≤n−1 (since ℓ_R≥2);
- in full slots, first stream at F_1 and last stream at F_(L_(R−1)+1), including their S^{-1} shifts in the first full slot. These are distinct times and disjoint coordinate support blocks.
Thus at every slot we may choose independent detector forms on these two blocks alone, setting other output-related blocks zero.

At slot z1 the mandatory e0 neighbor output is G_(1,0) and receives one unused detector from V_1. If its E-neighbor output also occurs, it is the D^{-1}a0 linear combination of G states, with nonzero coefficient at the chosen last ordinary time. Allocate a V_R detector there. It may also contain the first detector, but the two outputs form an invertible triangular two-row system on these detectors (first output only the first detector, second has nonzero last coefficient). If the E-output does not occur, no second detector needed.

For any other slot z≥2 with BOTH W outputs, give its first available detector to V_1 (at the first time) and second to V_R (at the last time). The two outputs are adjacent nonzero powers of D evaluated at a0 (negative powers in deficient slots, positive in full slots), on the two selected distinct time coordinates. The exact Fourier geometric-sum ratio from the root-of-cycle proof is injective, so the 2×2 coefficient matrix on these two detectors is invertible. Therefore their joint vanishing kills both detectors; they need not separately be unmixed. For a slot with one output, use an unused V_R detector at the last time (its Fourier coefficient nonzero). These assignments consume exactly u_* first-stream and C+1−u_* last-stream detectors as counted above. Along with A outputs they kill all r_0 token coordinates.

Every actual B vector used for these outputs can still be chosen nonzero on the needed adjacent control blocks by adding components at unused coordinates outside the union of that slot's G (or shifted/full F) supports, exactly as in the earlier proof. This leaves the assigned outputs unaffected and permits the same sequential M_z preserving each L_z. All actual transport eigenbasis, true pure label and rank-minor perturbation arguments remain unchanged. Thus the full packet rank is now proved for n>R, not n≥5R.

For R=1, use the root-of-cycle all-width addendum with this q' selected support and no extra deletions beyond the owner. Its n≥3 condition ensures the adjacent-power detector rank; all owner directions remain actual by §2. No change in its recurrence is required.

## 4. Actual outside-coordinate shift and pure consequence

The J=0 graph above had (M−2q')n outside coordinate radial kills. Remove Jn of them by choosing J whole outside physical W coordinate words, retain every actual active graph/deletion label. Their old span is independent of the removed outside space by exact active projection; the true owner projected directions are unchanged (indeed coordinate owner's W-star is entirely selected). In the larger mixed state with P=(M−q'−J)n+R, use Jm external A fibers to fill those J outside coordinates times all physical B basis vectors, including b0. They independently fill the removed outside⊗A⊗B and quotient to exactly the former active graph. The remaining external count is Q−1−Jm=q'm−(R m+C)/n−1, precisely the active packet count already proved full. Restoring coordinates gives the stated genuine perfect mixed rank.

This is the same legitimate outside reduction as earlier, now consuming the actual bounded-deletion relative packet, not projected-only ranks. Consequently the abstract one-missing-cell pure transfer applies to these broad local perfect families at its explicit arithmetic and density gates. No claim of every local P, arbitrary deletion count R≥q', or all AOP. No Lean or novelty-priority claim.
