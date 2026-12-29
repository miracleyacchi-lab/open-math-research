# Six-factor complete family: four binary modes and two larger axes with gap 2

**Theorem.** Every n≥1 gives nondefective secants of all ranks of X_n=(P¹)^4×P^{n−1}×P^{n+1} (vector dimensions (2,2,2,2,n,n+2), omitting trivial n=1). Proof uses fixed binary-parity corner, simultaneous old/edge rank opens, first-order real tangent perturbation, and seven small exact seeds n=2..8. No general AOP or priority claim. This is a full infinite near-equal six-factor family, not an isolated width experiment.

## 1. Stable arithmetic, parity kernel, finite starting range

W=(C²)^⊗4 dim16. Let q=8. A_n=C^n,B_n=C^{n+2}; ambient N=16n(n+2), tangent D=2n+5. r0=8n−4, N−r0D=20 exactly. When n≥8 we have D>20, so critical lower r0 and upper r0+1. At n≤7 we use explicit true critical pair seeds below.

Use even binary words as eight genuine coordinate owners w_v; radial U consists of the eight even rows, Q=W/U the eight odd rows. Each T_v is the radial line plus its four odd neighbors. ΣT_v=W, T_v∩U=Cw_v, K0=ker(Σ ⊕T_v→W) dimension24 identifies by projection with K_V={(z_v∈V_v):Σz_v=0}, V_v span of four odd neighbors. For distinct scalars θ_v the three moments M_j=Σ θ_v^j z_v, j=1,2,3, give an isomorphism K_V→Q³ (each odd row has four possible even owners and Vandermonde degrees0..3 invertible). This is the parity theorem's actual corner geometry, no finite corner test needed.

## 2. Induction at stable ranks

Embed n→n+1 by A=A_n⊕C a_+, B=B_n⊕C b_+. Put r old points in interior, with true old rank independent at r=r0 or full at r=r0+1. Their expanded tangent spaces give interior old span, edge P_A=span{w'_j⊗a_j}, P_B=span{w'_j⊗b_j}. Add eight genuine even corner points w_v⊗a_+⊗b_+. Corner W filled; edges add U⊗A_n,U⊗B_n. Exact quotient Q_A=(Q⊗A_n)/̄P_A, Q_B=(Q⊗B_n)/̄P_B. K0 is genuine relation at ε=0 in the new corner T_v columns. Moving physical axes to a_++ε x_v,b_++ε y_v sends first derivative on K0 to (Σ z_v⊗x_v mod edge,Q_B analogue), projecting into those exact quotients. This is the same direct block formula and polynomial rank perturbation proved in the equal/near-equal five-factor packages.

For r=r0 construct special old projected witness: choose eight odd basis pure W vectors per matching first n−2 A/B coordinate pairs (8(n−2) old marks). Choose twelve more W-pure vectors u_1,...,u_12, whose every eight odd projections are independent. Existence by nondegenerate projected cone and simultaneous finite opens. Assign A coordinate n−1 to u1..8 (full), n to u9..12 (partial L_A). Assign B coordinate n−1 to u5..12 (full), and n+2 to u1..4 (partial L_B), leaving B coordinates n,n+1 empty. Both projected edge ranks equal r0=8n−4. L_A,L_B complementary 4-dimensional spaces in Q because their combined eight projected vectors independent. Thus Q_A≅Q/L_A in coordinate n, Q_B≅Q⊕Q⊕Q/L_B in coordinates n,n+1,n+2. Define x_v=θ_v³ e_n, y_v=θ_v f_n+θ_v² f_{n+1}+θ_v³ f_{n+2}. The derivative map K_V→Q_A⊕Q_B is (M_3 mod L_A, M_1, M_2, M_3 mod L_B), an isomorphism by parity moments, since the two complementary quotients determine M_3. These are true old shared labels, not different marks for each edge.

For r=r0+1 append one extra old mark (w',e_n,f_{n+2}), with π(w') outside both L_A,L_B (nonempty by nondegenerate projected pure cone). Each edge quotient loses one dimension, so derivative composed with these quotient maps is surjective onto joint edge quotient dimension22. (Lower joint edge quotient dim24.)

For either r, exact projected edge rank and spanning of joint edges by old radial+corner arms+K0 derivative are nonempty polynomial rank-open conditions by these special physical witnesses. They hold in the same irreducible old physical list factor parameter space as induction interior-rank open. Their intersection is nonempty; choose a single old set satisfying both. The special witnesses need not themselves have the old interior rank. Keep old marks fixed during ε motion.

Lower: at ε=0 interior residual20, edge residual24, corner0. Derivative on genuine K0 gives rank24 into coker. Ordinary first-order rank lemma (invertible rank block and Schur complement determinant coefficient) gives total residual≤20 for some finite ε. New list length r0+8 equals new r0, its expected rank N_new−20; thus every column independent. Upper: interior filled, edges residual22, corner filled. K0 derivative surjects onto coker22; perturbation gives full rank at new length r0+1+8=new ceil. This proves both stable ranks for all n≥8 from the exact n8 seed, hence all ranks there.

## 3. Finite range exact physical certificates

For n=2,...,8, use literal factor coordinates with entries1..100 in GF101, standard normalized chart (first coordinate1), radial value and all actual basis derivatives in physical factor axes. Each of seven exact lists includes the true upper count, prefix true lower count. Fixed minor rows/columns and pivot sequence recorded, and independently replayed with bounded signed16 entries/mod101, 48-column block integer elimination (32-bit products sum≤48·10000<2^31). The positive determinant residues prove integer physical Jacobian minors nonzero in characteristic0. No large-width extrapolation based on rank tests. The table is:
```
n floor rank_floor det_floor ceil rank_ceil det_ceil (mod101)
2 14 126 17 15 128 67
3 21 231 93 22 240 51
4 29 377 25 30 384 52
5 37 555 86 38 560 45
6 45 765 88 46 768 59
7 53 1007 9 54 1008 53
8 60 1260 85 61 1280 3
```
All fixed replays PASS, largest 1280×1281 physical matrix. n1 is (2,2,2,2,3), already checked in FIVE_FACTOR_NEAR_EQUAL_LARGE_AXES_PROOF.md (6/7 marks det98/43 mod101). Deletion/extension from true floor/ceil gives all ranks for each small n. This plus §2 mathematical induction proves the whole family.

## 4. Reproduction
```
python3 verify_six_factor_gap2.py six_factor_gap2_n2.json six_factor_gap2_n3.json six_factor_gap2_n4.json six_factor_gap2_n5.json six_factor_gap2_n6.json six_factor_gap2_n7.json six_factor_gap2_n8.json
```
Generator, fixed literal points/minors, independent replay, exact log and SHA:
```
d04ddc271bb426331ffb8a04c6bdd0f2417d3ba9f02af5eb9145a06d05a21f4f  verify_six_factor_gap2.py
674b1c066e37a73bfabe47e55dbb56cc34415ba770de5c7a7d66ba989a5f97f4  generate_six_factor_gap2.py
6b51671677d9e9cc9295629f0d66b9c335fa31ea1862c3a0dd4aa2dec465f923  six_factor_gap2.log
7dafefb18b9abb0bb51613f21588f4fcaa9031390e8a6bddbf5b211368090060  six_factor_gap2_n2.json
eadb24b5fb4785c8e86c238ba96e0f48a07ff31cf1b168e959ba7c301d825e6d  six_factor_gap2_n3.json
eafc85785cf72edbea14115fb2b5c40974bd81bab9909debc9dd3fe260f6465e  six_factor_gap2_n4.json
b0332edb2e10e76445b1769990e04e55d643d411382b9e525faca486b71efc44  six_factor_gap2_n5.json
b68fccfec730c42ef759340556185d50f7239de41b5c8470f88d86c5369821be  six_factor_gap2_n6.json
87f3aa308fcda36d156484e590ce57159913f95ef35c12325572f01a2d2afa43  six_factor_gap2_n7.json
7f7ce997a1c11ce95fc8d21db49052cd3a624943df756f231668968335886478  six_factor_gap2_n8.json
```
No Lean/H3 work. Other gaps or k are not inferred from these finite seeds.