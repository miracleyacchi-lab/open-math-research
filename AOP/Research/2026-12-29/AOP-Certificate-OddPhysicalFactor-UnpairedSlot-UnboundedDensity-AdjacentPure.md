# Odd physical factor: insert one unpaired transport slot into the actual interval control

This extends the denominator-unbounded local one-owner perfect and true pure adjacent affine theorems from an even physical factor to an ODD physical factor. One unpaired coordinate word is retained as an intermediate transport slot between E0 and e0; it supplies the additional genuine W-neighbor of the coordinate owner. The arbitrary scaled pure deletions skip that intermediate slot and still impose exactly the split recurrence in the normalized limit. All other true physical and relative rank checks are explicit.

Combined with the preceding even-core theorem, this supplies denominator-unbounded rational density bands for EVERY fixed physical core with at least two nontrivial factors (including all odd factor dimensions). It does not establish every aspect lattice or all AOP.

## 1. Parameter family

Let W have an odd physical factor of dimension 2u+1 (u≥1) and other nontrivial factors with projective dimension sum v≥1 and ambient product D_other. Thus M=(2u+1)D_other, w=2u+v, C=w−1. Choose a half support count
   u+v≤q'≤u D_other
as in the selected half-star support construction of AOP-Certificate-BoundedDeletion-Control-AnyRatioWidth-SelectedHalfOutside-Addendum.md applied to the paired 2u coordinates of this physical factor. Its last half word differs from E0 in a lower digit, its coordinate owner half-star is all retained, and all selected moment Fourier vectors are actual pure. The unpaired coordinate of the odd factor is treated separately below.

Choose 0≤J≤M−2q'−1, n≥3, 1≤R<n, gcd(n,R)=1. For R≥2 require n≥R+2 if the selected E1 is a W-neighbor of E0, as in the unbounded scaled-deletion theorem; if E1 is not a neighbor permit all n>R. R1 uses the direct root-of-cycle single-stream proof adapted below. Set
   P=(M−q'−1−J)n+R, H_0=q'n−R≥C.
At B width m assume the exact perfect Q=(q'+1+J)m−(R m+C)/n is integer positive. Put d=(R m+n+C)/n integer and require sufficiently large m, in particular d≥8R(n+2C+2) and 0<d<m. Then one true owner, P−1 external B fibers and Q−1 external A fibers have FULL genuine mixed rank.

We also establish the lower special-present plus missing-zero-owner JOINT shared A augmentation analogue used in AOP-Certificate-UnboundedDensity-ScaledControl-JointRow-OffsetArithmetic.md, including no gcd(p,M)|C pure arithmetic restriction. Consequently for each reduced density p/n with p=P in these bands and sufficiently large denominator n≥C+M, the true nonperfect affine adjacent-rank pure families follow in §8.

## 2. Genuine physical graph with one retained unpaired slot

Split the chosen odd factor into two parallel blocks of u coordinates and one unpaired coordinate. Use the selected additive q' half words E_z,e_z. Let L be the actual W coordinate word using the unpaired factor coordinate and the SAME lower word as E0. Kill all outside physical coordinate words EXCEPT L, tensored with the A basis. There are M−2q'−1 such outside words. For the paired halves take the q'n actual pure graph Fourier eigenmarks of cyclic T on half support and D the q'-th root of the forward A cycle K_A (same explicit Fourier construction as earlier). These graph marks have zero coordinates in the unpaired physical factor, so no L contributions. They eliminate the e half via T⊗D. The exact quotient is
   span of E_z⊗A, together with independent L⊗A,
   e_z a ↦ E_(z+1 mod q') D a.
The old radial count before extra deletions is (M−2q'−1)n+q'n=(M−q'−1)n.

Take actual coordinate owner deletion E0 a0 and R−1 further true old pure radials (E0+λ_i e0)a_(L_i) at L_i=floor(i n/R), i=1,...,R−1, as in scaled pure-radial proof. Their exact projected E0 components prove independence, and E1 components λ_i D a_(L_i) are independent of span(a0,D a0): D^{-1}a0 has every coordinate nonzero and the time indices omit 0 and at least one other. Thus they preserve the actual owner residual tangent as proved in even case. Here the actual owner has in addition exactly ONE genuine nonradial W neighbor in unpaired coordinate, namely L a0, independent in the extra L slot. All paired/lower Hamming neighbors are the same retained ones as before; e_(q'−1) not owner neighbor, and every other unpaired word differs also in a lower digit so is not a Hamming neighbor. Hence true residual A/W rank is n+C, with the one extra L a0 owner direction recorded. No omitted outside coordinate is a required owner neighbor.

For J=0 the total radial count is P=(M−q'−1)n+R. The quotient including owner radial deletion has dimension n+H_0, H_0=q'n−R. All marks are actual pure at every finite nonzero λ_i.

## 3. Actual extra transport slot

At slot E0 use m−d external A fibers with true W labels E0+μ L and B eigenvectors of T0 on L_0⊂B. Then use m full fibers with W labels L+μ e0 and B eigenvectors of a transport T_L on full B. For all z≥1 use m full fibers E_z+μ e_z as earlier. These are ALL actual pure W vectors, because each pair differs only in the chosen odd physical factor and has the same lower word. Their total (q'+1)m−d is exactly Q−1 for J=0. As before, first permit arbitrary invertible transport matrices as a polynomial rank-minor specialization, then perturb to simple spectra and use actual eigenbases.

Let f_z:A→B^* and f_L:A→B^* be a dual annihilator on this active quotient. Full slots z≥1 eliminate as before:
   f_z(a)=(-1)^(q'−z) R_z f0(D^(q'−z)a),
   R_z=T_z^*...T_(q'−1)^*, R_(q')=I.
The additional full slot equation is
   f_L(a)+T_L^* f_1(Da)=0.
The deficient first slot is f0(a)+M0^* f_L(a)∈K, where K=ann L0 and M0 preserves L0 with restriction T0. Choose S shift by d on B^* coordinates, K'=first d coords, K=S^-1 K'. Introduce an independent invertible dual operator mathcalM preserving K (later scaled blocks). Set
   T_L^*=−(M0^*)^-1 mathcalM,
   R_1=(-1)^q' mathcalM^-1 S^-1.
Then exactly, for F_t=f0(a_t),
   f_1(Da_t)=−mathcalM^-1 S^-1 F_(t+1),
   f_L(a_t)=−(M0^*)^-1 S^-1 F_(t+1),
   F_(t+1)=S F_t+U_t, U_t∈K'.
(The signs follow by substituting both full eliminations, and F0=Fn=0 is the owner radial deletion.) All suffix R_z for z≥2 remain freely selectable invertible matrices, determining T_z by ratios.

The actual added deletion (E0+λ_i e0) a_(L_i) SKIPS the L intermediate slot and imposes exactly
   F_(L_i)+λ_i f_1(Da_(L_i))=0,
equivalently mathcalM F_(L_i)=λ_i S^-1 F_(L_i+1).
This is IDENTICAL to the earlier even scaled-control deletion equation, now with mathcalM instead of M0^*. Thus block scales of mathcalM are free, independent of M0 used for the extra unpaired owner output.

## 4. Arbitrary split thresholds and independent token streams

For R≥2 use the earlier exact arbitrary threshold arithmetic: segment lengths ℓ_i=L_i−L_(i−1), desired positive token dimensions f_i with sum r_0=n+C, thresholds
   D_i=i m+Σ_(a≤i)f_a−L_i d = frac(i n/R) d + bounded error ≤r_0.
Choose f_i by the detector assignment of §5 below. Coprimality and large d make all thresholds distinct, sorted by fractional part, with gaps >2r_0+1. Partition K'=first d-coordinate block into tail-ordered control groups according to the sorted thresholds, and use their shifted blocks in K. Set mathcalM block diagonal there with scale ρ^{-2g} times fixed invertible L_g in ascending group g=0,...,R−1, complement invertible scale1. For threshold rank j set actual λ_i=ρ^{-(2j−1)}. In the exact deletion equations mathcalM F_t=λ_i S^-1 F_next, row normalization at finite ρ gives a finite limit: on groups before threshold the condition S^-1F_next=0, after threshold F_t=0, outside K the recurrence makes them equivalent. Hence the LIMIT conditions are precisely the prescribed split boundaries F_t+S^-1 early-controls=0. The exact split arithmetic of the previous interval proof gives R independent token streams of sizes f_i, with states F_t disjoint coordinate supports, last state of each nonfinal segment in its first-f_i tail boundary block, first initial token's S^-1 shift in the last f_1 coords of first scale group g0. All those state support facts carry unchanged because the recurrence and thresholds are identical. No claim that arbitrary normalized deletion equations hold before taking limit; they are the explicit finite equations from actual pure marks.

For R=1 there are no internal thresholds; choose mathcalM arbitrary invertible as desired (one scale1 group). The same recurrence with single control block and F0=Fn=0 gives the exact one-stream token dimension r_0, by consecutive shifted block overlap.

## 5. New unpaired owner output and complete actual detector assignment

At E0 the n−1 A owner residual outputs are F_t(b0)=0 (t≠0), on disjoint state support blocks. They consume ℓ_i detector coordinates in each nonfinal stream, ℓ_R−1 in final, as in earlier proof. Choose b0 with the corresponding restrictions; its nonzero output on each internal final state in K and ordinary last terminal state ensures nonzero pairing on every control tail block. Give it also a nonzero coefficient in an unused complement-control coordinate if needed (the complement has unused coordinates by large d and r<n exact state support count). Thus b0 outside L0, with nonzero restrictions on every scale group.

There are now TWO mandatory first-stream W outputs:
- paired neighbor e0: f1(D a0)(b0)=−(S^-1F1)(b0'), where b0'=mathcalM^{-vee}b0, as earlier scaled proof. At scale limit choose g0 block detector via arbitrary fixed invertible L_g on that block, while other K groups vanish. Complement components freely selectable and finite.
- unpaired neighbor L: f_L(a0)(b0)=−(S^-1F1)(b_L), with b_L=M0^{-1}b0. This is a genuinely separate actual direction at same first token block. Choose b_L to impose a DIFFERENT coordinate detector than the e0 output, nonzero on S^-1F1⊂K (so b_L outside L0). As b0 also outside L0, choose invertible M0 preserving L0 with M0 b_L=b0. This is compatible with independently chosen mathcalM; T_L then determined by their product. Thus two independent detectors on the same first-stream token using two physical W neighbors are realized.

If E1 W-neighbor output also present, it is f1(a0)(b0), same coefficient combination of S^-1F_t at b0' as earlier (D^{q'−1} has every coefficient nonzero). For R≥2,n≥R+2 assign its detector to the internal segment with fractional threshold 1/R (smallest original threshold); its final state shifted by S^-1 lies wholly in complement of K, exactly as prior proof. Choose the freely selectable complement part of b0' to give this detector; any leakage from first e0 detector is triangular. If R1, use an ordinary shifted state distinct from t1 to assign this possible E1 output (n≥3); it too can be selected via the same arbitrary invertible mathcalM, without scales because no additional deletions. If E1 absent this detector not needed, allowing n>R.

For every full slot z≥2, treat its one/two actual W-neighbor outputs by the same Fourier coefficient independent ratio proof as earlier. Assign one to last stream if one; if two assign one first and one last, at distinct selected states. Choose b_z=R_z^vee b0 arbitrarily to realize those detectors on disjoint supports; common invertible R_z available. For R1 all are the same single stream; assign their one/two output functionals via distinct time blocks using the same coefficient-row independence on t=1,...,n−1. This case n≥3 gives at least two blocks as needed.

Allocate f_i initially to include its A output count plus all these W detector assignments: first gets TWO (e0,L) and one for each z≥2 double-output slot; E1 if present assigned to smallest-threshold stream, all remaining W extras to last. Total W neighbors w=C+1, so total f sum n+C. All dimensions fit the large split bounds, with each f_i>0. Threshold ordering by fractional part is independent of these bounded allocations. With these choices our true owner outputs impose r_0 distinct detector coordinates (or triangular/invertible two-row mixtures of them). Hence all limiting tokens vanish.

The same finite-rank argument applies verbatim: every normalized exact dual deletion equation at finite ρ has the just-analyzed limit; owner outputs involving mathcalM inverse have finite limit (tail scales≥1), f_L output uses fixed M0 and independent of those scales; all other suffix outputs fixed. Limit dual system full column rank implies a nonzero minor for sufficiently small finite ρ. At such ρ all graph marks, deleted radials and owner actual fixed, all transports invertible. Perturb arbitrary transport matrices on fixed L0 and B to dense simple-spectrum loci while retaining rank, and use their eigenbasis columns. The final external labels E0+μ L, L+μ e0, E_z+μe_z are genuine pure physical. Thus actual mixed perfect full rank proved.

## 6. Outside shift

For general J remove J outside physical W words' n radial kills, leaving the retained L word untouched. Actual old span injects modulo those removed coordinates, by its independent active graph projection. Fill those J outside spaces by Jm external actual A fibers for each removed coordinate word×each physical B basis. Quotient restores exactly the active graph and owner; Q−1−Jm=(q'+1)m−d required. All active owner directions (including L neighbor) still present. Therefore restore independently filled outside rows to get exact full rank.

## 7. Joint special-lower and missing-zero-owner affine offset

The proof of AOP-Certificate-UnboundedDensity-ScaledControl-JointRow-OffsetArithmetic.md carries over literally with the additional L owner detector above. To be explicit, choose integer ε≥0 with Δ=C+ε≤n−1. The special K1 lower cell has d_s=(R m+n+C+ε)/n, and the missing K0 cell d_m=(R m+C)/n after outside reduction. (Their active external counts are (q'+1)m−d_s or −d_m.) They use the SAME row graph, SAME pure old deletion labels (E0+λ_i e0)a_(L_i), and independently chosen transport matrices in their own B spaces including the full L edge. In special cell increase the token dimensions by ε residual detectors allocated across selected distinct A time indices. In missing cell there is NO owner puncture at any slot, including L; choose token counts totaling C at other time indices. Their threshold ordering is identically by frac(i n/R), since widths sufficiently large and bounded token corrections, so the same λ_i scales work in both cells. In R1 one-stream case no deletion thresholds. The special owner outputs kill exactly n+C assigned token coordinates as above (including two first detectors), leaving ε. In missing cell all C remain. Choose actual new W=E0 shared, and independently selected new B components in the two B blocks so at each assigned A time the combined dual output F^s_t(b_new,s)+F^m_t(b_new,m) kills exactly its residual token, with disjoint assigned times. Possible by disjoint state supports and Δ≤n−1. Thus actual combined new A-fiber kills all residual cokers at the normalized limit. Old limit lower ranks exact by count, then finite common scale nonzero minors give actual special and missing lower independence and their joint augmented full rank, and simple-spectrum perturbation realizes all physical packet fibers. A row with only a missing cell as deficiency uses the SAME zero-owner control alone, allocating its D≤n−1 token dimensions to distinct times and the new shared E0 output; hence does not need a separate full natural-density odd projected theorem.

## 8. Genuine pure adjacent families for every fixed odd core, exact arithmetic and scope

Set p=(M−q'−1−J)n+R, q=M n−p=(q'+1+J)n−R. For n≥C+M and reduced fractional R/n in the stated gates, gcd(p,n)=1, g=gcd(p,M)=gcd(p,q). Choose ε∈[0,g−1] with C+ε≡0 mod g, hence C+ε≤n−1. Put p+1 B columns with D_j=C except one special D_*=C+ε. As in the earlier pure joint-row theorem solve p I≡Σ_j [−D_j n^-1] mod q, possible by the choice of ε, and allocate positive missing counts L_j congruent to I−Q_(0,j), sum I, for all sufficiently large I. Each row width n, col j width m_j=(n(I−L_j)+D_j)/q. Exactly one missing cell per row. All normal present owner cells actual full by §1/§6. Special-present rows joint lower+shared augmentation by §7, and single-missing rows by its final zero-owner control. Their local rank conditions are nonempty opens in the common physical product (joint row ranks in same old graph, independent other-column labels), while one shared new W label and all B components are common parameters. Therefore intersect all rank opens simultaneously as in earlier pure theorem. The actual coordinate row/cell decomposition and new A velocities fill each row's deficient coker.

The old pure r=pI has independent expected rank, new r+1 full, at
   a=n I, b=[p a+(p+1)C+ε]/q.
The expected excess of old is −(C+ε)I with 0<(C+ε)I≤a−I<a+b+C. Thus true adjacent critical ranks and all-rank expected dimensions hold.

For fixed odd core (all physical dimensions odd) choose any odd factor and q'=u+v minimal half star. J ranges 0..M−2q'−1, so integer L=M−q'−1−J ranges q'..M−q'−1. Reduced rational p/n=L+R/n with R≤n−2, gcd1 and n sufficiently large are dense in (q',M−q'), and all have the stated exact nonperfect pure affine families (no extra p/M gcd condition). Prime large n and nearest R to the desired fraction suffice. After transposition the asymptotic aspect interval is dense for 1≤aspect<(M−q')/q'. This proves denominator-unbounded density and actual affine families for arbitrary fixed odd core, complementing every even core result. It is not a proof for every integer pure pair, full real-interval interpolation, or all AOP. The literal remaining n=R+1 special case requires E1 absent (unless complementary orientation provides a separately proven family). No Lean verification or publication-priority assertion.
