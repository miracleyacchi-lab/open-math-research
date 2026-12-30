# All even minimum-three square lower ranks (except known 3×4×4 defect)

30 December 2026 JST. New exact mathematical induction for b=c=2m,m≥3 at true floor r=3m−1, using one fixed literal 3×6×6 base and a three-mark donor. This resolves the even-square lower subcase left unsupported by Strassen Proposition4.7 (which is ceiling only) and false unqualified Friedland Eq.(5.3) floor phrase at m=2. No arbitrary rectangular gap claim.

## 1. Statement and base

For every integer m≥3, there exist r=3m−1 actual pure marks in A⊗B⊗C with dim A=3, dim B=dim C=2m, whose affine tangent spaces sum independently (rank r(4m+1)). This is the true floor:
    floor(3(2m)²/(4m+1))=3m−1
since 3m−1≤12m²/(4m+1)<3m for m≥1. Consequently all subcritical ranks have expected dimension by subset monotonicity. Strassen 1983 primary Proposition4.7 (DOI 10.1016/0024-3795(83)80041-X) gives exact even square ceiling3m, hence all ranks for m≥3. At m=2 rank5 is known defect1 by AOP Prop4.10; excluded. At m=1 elementary two-mark tangent independence (or separately known unbalanced boundary) not used in induction.

Literal base m=3, r=8 in 3×6×6. Raw actual integer factors and complete pivot evidence frozen
    `AOP-2-A3-EvenSquare-Lower-Base-3x6x6-r8-GF1009.raw.json`
with eight x,y,z tuples, modulus 1009 prime, rank104, 104 zero-based pivot columns and input rows.
Exact executable verifier
    `AOP-2-A3-EvenSquare-Lower-Base-3x6x6-r8-replay.js`
builds the actual 108×120 tangent-column matrix: at each mark x⊗y⊗z include all A arms e_i⊗y⊗z, all B arms x⊗e_j⊗z, all C arms x⊗y⊗e_k, row ordering (i*6+j)*6+k and columns mark/axis/position. Exact GF1009 elimination (Fermat inverses) rank104=8(3+6+6−2), all pivot data recorded. Lane literal replay passed (rank104, no repeated width scans). A nonzero 104 minor modulo prime is also nonzero over integers/complex, proving exact characteristic-zero tangent independence (dimension upper bound 104). Root independent replay requested; no Lean claim.

## 2. Appended three-mark donor and exact 3-dimensional relation space

Assume true independent old r=3m−1 marks at A3,B_old=C_old=2m with m≥3. Append B_new,C_new each dimension2 (direct summands), add three donor marks
    a_j=e_j (j=1,2,3),  b_1=c_1=u=(1,0),  b_2=c_2=v=(0,1),  b_3=c_3=u+v.
Local donor block A⊗B_new⊗C_new dimension12. At each donor tangent use all three A-arm columns (radial included), one B_new complement velocity b2 for j1, b1 for j2,j3; similarly C_new c2 for j1,c1 for j2 and chosen c2 for j3 (any nonradial complement; use c2 for j3 below). Thus 5 columns per donor, total15. In each A slice e_j, all three A arms from donors span M=span(E11,E22,E11+E12+E21+E22) dim3, and the own B/C complement columns add an offdiagonal direction, so full matrix slice dim4. Thus local rank12, exactly3 relations. Write elementary b,c tensors, suppress e_j factor:
    R1: b2 c2 − b3 c3 + b1 c1 + b1 c2 + b2 c1 = 0,
    R2: b1 c1 − b3 c3 + b2 c2 + b2 c1 + b1 c2 = 0,
    R3: b1 c1 − b2 c2 − b1 c3 + b3 c2 = 0.
For relation R_j all terms b_t c_t with e_j are A-arm columns on mark t (including own radial when present); terms b_j*c_other and b_other*c_j are chosen own C/B complement arms, respectively, with their signs. R3 has no own radial term and uses B complement b1, C complement c2. Each relation nonzero, independent by distinct A slices, and they span all three-dimensional local kernel.

At the original block-diagonal mark tuple, full ambient tensor decomposes into:
    A⊗B_old⊗C_old,   A⊗B_new⊗C_new,
    A⊗B_old⊗C_new,   A⊗B_new⊗C_old.
Old core tangent independent by induction; donor core rank12 with above3 dependencies. The two CROSS blocks will each have all its own tangent columns independent and cokernel2. Their combined cokernel will detect the donor3 relations under physical donor perturbations.

## 3. Actual cross quotient and explicit old mark rank witnesses

First cross block A⊗B_old⊗C_new. Donor B_old arms span B_old⊗span(e_j⊗c_j,j=1..3), dimension6m (independent). Quotient is B_old⊗Q_C, where Q_C=⊕_{j=1}³ (C_new/⟨c_j⟩) dimension3, identify by normals
    ν_1(c)=c_2, ν_2(c)=c_1, ν_3(c)=c_1−c_2.
For old mark i with actual A vector x_i=(x_i1,x_i2,x_i3), old B factor y_i, C factor arbitrary, its two new C-arm columns in quotient span y_i⊗W(x_i), where W(x) is image of C²→Q_C, c↦(x_j ν_j(c))_j. For x coords nonzero this is a 2-plane and its normal n(x)=(1/x_1,−1/x_2,1/x_3), since ν1−ν2+ν3=0. Map x↦normal birational on all nonzero coords, so choose all old x_i generic with every triple n(x_i) independent. Physical same old A marks used in both cross blocks. Donor b_j=c_j, so opposite cross quotient Q_B is identified by same ν_j, and old B_new arms there give z_i⊗W(x_i) for old C factors z_i.

Special old B factor witness only for cross rank: decompose B_old into m coordinate 2-planes. Assign 3 old labels per each of m−1 planes, B factors (e,f,e+f). On a plane, annihilator of y_i⊗W(x_i) consists of covector pair L_e,L_f∈Q_C^* with L_e∈⟨n1⟩, L_f∈⟨n2⟩, L_e+L_f∈⟨n3⟩. Independent three normals force both zero. Thus each such block fills dimension6 using its six actual columns. Remaining two old labels assign to last 2-plane factors e,f, independent four columns; cokernel dual exactly e^*⊗n(x_i1),f^*⊗n(x_i2). Hence entire quotient old column rank 6(m−1)+4=6m−2=2r (all independent), cross full actual column rank 6m+2r=12m−2 and ambient dimension12m, cokernel2.

In old C factors choose SAME structure but with a DIFFERENT last pair of old labels: e.g. first last pair indices1,2, second last pair indices1,3. Possible r≥5; partition remaining r−2=3m−3 labels arbitrarily into triples on other m−1 coordinate 2-planes. Every triple normals independent for the chosen common generic x, so same dimension and opposite cokernel dual exactly its pair normals. Both cross ranks are genuine physical simultaneous witnesses, using one x and independent old B,C factors. Old core rank not required at this special cross witness; later rank-open intersection supplies it.

## 4. Physical first-order donor relation leakage detects all three

Perturb donor actual b_t→b_t+ε δb_t with δb_t∈B_old and c_t→c_t+ε δc_t with δc_t∈C_old, keeping a_t=e_t fixed. Old marks unchanged. Use same complement velocities on donor local tangent columns as before (remain complementary to perturbed b,c because their B_new,C_new projections unchanged), and donor outside velocities spanning old axes. Thus tangent columns all actual for small ε, number fixed equal sum of full tangent dimensions.

Compute derivative of each three local relation column combination R_j in the two cross blocks (not independent imagined velocities). For cross B_old×C_new, A-arm b_t c_t gives derivative δb_t c_t; own C-arm b_j c_other gives δb_j c_other; own B-arm b_other c_j has no B_old leakage. Reduce by ν_j on C_new/c_j:
- R1: δb2 c2−δb3 c3+δb1 c1+δb1 c2, ν1 gives δb1+δb2−δb3.
- R2: δb1 c1−δb3 c3+δb2 c2+δb2 c1, ν2 gives same.
- R3: δb1 c1−δb2 c2+δb3 c2, ν3 gives same (ν3(c1)=1,ν3(c2)=−1).
All in respective A slice e_j. Thus after quotient by donor outside arms, cross B leakage of R_j is exactly v_B⊗e_j^Q with
    v_B=δb1+δb2−δb3 ∈ B_old.
For opposite cross A⊗B_new⊗C_old use symmetric ν_j on B_new/b_j and derivative of own B-arm instead; R1/R2 symmetric, R3 δc1 b1−δc2 b2−δc3 b1, ν3 gives δc1+δc2−δc3. Thus opposite leakage exactly v_C⊗e_j^Q with independently arbitrary v_C=δc1+δc2−δc3. No mixed ε² derivative needed. Choose δb1=v_B, δc1=v_C, other tilts0 to realize arbitrary these.

Take v_B=e+f in last B_old plane of §3, v_C=e'+f' in last C_old plane. Linear combination Σ_j q_j R_j produces coker coordinates in B cross (n(x_1)·q,n(x_2)·q) and C cross (n(x_1)·q,n(x_3)·q), by respective actual dual cokernel witnesses. Three normals independent, so the combined derivative on donor kernel C³ to CROSS quotient total dim4 is injective. This is exact physical leakage from existing donor relations, not separate arbitrary cross maps. All cross rank and derivative rank conditions are nonempty opens on common old x,y,z and δb,δc parameters (use rational quotient pivot charts), proved by actual special marks above. Old core true independence is independently a nonempty open by induction. Irreducible actual old pure mark tuple space × tilt space ensures common witness. We use old core independence AFTER intersecting these opens, not claim block coordinate old marks already independent.

## 5. Rank and induction

At ε=0 choose for old marks bases of their old tangent spaces via actual A/B/C complement columns (r*(4m+1) independent by induction). Extend each old mark with 2 B_new and 2 C_new arms. For donor marks use 15 local columns specified and 2m B_old plus 2m C_old outside arms per donor, all actual complement directions. At every ε their total number equals (r+3)*(4(m+1)+1), the full expected subcritical rank at m+1. At ε=0 direct tensor-block support gives old core rank independent, both cross sets entirely independent, donor core precisely3 relations. Thus total tangent-column kernel exactly span(R1,R2,R3). Derivative modulo original image detects all 3 by §4. First-order Schur/minor argument: take independent baseline columns as pivots and these relation combinations as remaining columns, project into original image quotient, divide their leading perturbations by ε; limit gives rank3, so some full expected column minor nonzero at small ε≠0. Consequently actual tangent independence at 3×(2m+2)×(2m+2), r+3=3(m+1)−1. Induct from literal m=3. The ambient deficit m+2 nonnegative; rank cannot exceed expected, equality proved.

This closes the exact even-square min3 lower family m≥3 independently from generic ceiling. Known odd-square lower is separately `AOP/Research/2026-12-29/PROOFS/ALL_K_MATCHED_NORMAL_BANDS.md` at immutable Git commit d4686031ddfe1cca14109cf7568912b318bff14f blob2d654b420968f30037306dd3d0add9107f33304c, r=3p for b=2p+1; Strassen odd hypersurface at r=3p+1, generic rank3p+2. 3×4×4 rank5 explicit known defect AOP4.10, other ranks known. No min3 rectangular general inference.