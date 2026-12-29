# Five-factor near-equal large axes: (P¹)^3 × P^{a−1} × P^{b−1}, 0≤b−a≤2

**Theorem.** For all integers a,b≥2 with |a−b|≤2, the five-factor Segre X_{a,b}=(P¹)^3×P^{a−1}×P^{b−1} has all secants of expected dimension. The equal-axis case a=b is established in FIVE_FACTOR_EQUAL_LARGE_AXES_PROOF.md (a=b=2 also CGG known). Here we prove b−a=1,2 uniformly by the same fixed-corner simultaneous-motion induction and new exact base certificates. The classical defective four-factor family (P¹)^2×P^{d−1}×P^{d−1} is not being asserted nondefective; the extra third binary factor is essential. No unrestricted AOP, bibliographic priority, or Lean claim.

## 1. Reused fixed corner and perturbation lemma
W=(C²)⊗³ dim8, U=span(w_1,...,w_4) dim4 from previous fixed seed. ̄W=W/U dim4. T_i affine tangents at w_i, ΣT_i=W, T_i∩U=Cw_i, V_i=π(T_i) are hyperplanes of ̄W, ∩V_i=0. K₀=ker(⊕T_i→W) dim8 ≅ { (v_i∈V_i):Σv_i=0 }. α_i=0,1,2,3; β_i=0,1,4,9. Reused isomorphism
 L:K_V→̄W², v↦(A_v=Σα_i v_i, B_v=Σβ_i v_i).
Exact corner mod101 evidence and characteristic-zero lift are in previous package. Perturbation lemma: for polynomial column map M(ε), if induced derivative ker M(0)→coker M(0) restricted to given kernel subspace has rank s, then generic rank M(ε)≥rank M(0)+s.

## 2. General same-δ induction layout
a=n, b=n+δ. Embed A'=C^n, B'=C^{n+δ} in A=A'⊕Ca₊, B=B'⊕Cb₊. Old physical list w'_j⊗a_j⊗b_j in interior. Their expanded tangent span is old interior span plus separate edge spaces P_A=span(w'_j⊗a_j), P_B=span(w'_j⊗b_j); no corner. Add four corner points w_i⊗a₊⊗b₊, filling the corner W and adding U⊗A',U⊗B' to two edges. Therefore exact edge quotients
 Q_A=(̄W⊗A')/̄P_A, Q_B=(̄W⊗B')/̄P_B.
K₀ is always a genuine tangent column relation subspace at ε=0 from the new corner W tangent columns. Move new physical points to w_i⊗(a₊+ε x_i)⊗(b₊+ε y_i), for x_i∈A',y_i∈B'. First-order derivative on K₀ is precisely the actual joint map (Σ π(z_i)⊗x_i mod Q_A, Σ π(z_i)⊗y_i mod Q_B), from expansion, as in previous proof.

All conditions below (edge projected rank and joint derivative surjection) are nonempty Zariski opens on the *same old physical point variables*. They are proved by explicit special old configurations, then intersect with the nonempty old interior rank-open given by induction. The special witness itself need not satisfy the interior condition. Projection ranks are bounded above by list length or ambient dimension. Joint derivative surj is expressed as full row rank of the combined edge spaces and the image of a fixed basis of K₀, an ordinary polynomial minor.

## 3. Difference δ=1: both critical ranks
N=8n(n+1), D=2n+3. For n≥2, N−(4n−2)D=6, 0<6<D. Floor r^−=4n−2, ceil r^+=4n−1.

At lower old list length r^−, the target projected ranks of ̄P_A,̄P_B are both r^−, so Q_A dim4n−r^−=2, Q_B dim4(n+1)−r^−=6. Construct the special old physical configuration as follows. Choose n−2 full groups of 4 projected pure basis vectors in ̄W, placed into matching coordinate pairs in the first n−2 A'/B' axes; these give 4(n−2) old points. Then choose six W-pure vectors u_1,...,u_6 whose projections have the property that every four are independent. Such six exist because the projected pure cone spans ̄W: for any subset of four the independence condition is nonempty open in the same six-point product space. Assign these remaining six physical points to:
- A' coordinate n−1 for u_1,...,u_4, and n for u_5,u_6;
- B' coordinate n−1 for u_3,...,u_6, and n+1 for u_1,u_2.
Leave B' coordinate n empty. The same six point factors use these A' and B' coordinates respectively; they are not independent point selections for edges. Denote L_A=span(πu_5,πu_6) and L_B=span(πu_1,πu_2). Their direct sum is ̄W. We have
 Q_A≅̄W/L_A in coordinate n,
 Q_B≅̄W in coordinate n ⊕ ̄W/L_B in coordinate n+1.
Choose x_i=α_i e_n, y_i=β_i f_n+α_i f_{n+1}. The derivative map on K_V is (A_v mod L_A, B_v, A_v mod L_B). Since L_A∩L_B=0 and complementary dimensions2+2, the two quotients of A_v together determine A_v. By L isomorphism this derivative map is an isomorphism to the 8-dimensional joint edge quotient.

At upper old list length r^+=r^-+1, use same witness plus one physical point w'⊗e_n⊗f_{n+1} with π(w') in neither L_A nor L_B. Existence: projected pure cone is irreducible and spans ̄W, hence not contained in union of two proper linear subspaces. This decreases each edge quotient by one dimension (Q_A to1, Q_B to5). The preceding derivative isomorphism composed with these quotient maps is surjective.

Choose one old physical configuration satisfying corresponding interior rank inductive open and cross/derivative rank conditions. Lower interior residual6, edge residual2+6=8, corner0 ⇒ ε=0 coker14. After moving four corner points the derivative on K₀ has rank8, residual≤6. New number of points r^-+4 and new D=2n+5 give expected residual exactly6; hence all new lower tangent columns independent, no defect. Upper interior coker0, edge coker1+5=6, corner0; derivative on K₀ rank6 fills all. New number r^++4 is exactly the new ceil. This proves both critical inductive steps.

Base n=2: X=(2,2,2,2,3), ambient48,D=7, floor6 rank42 from fixed 42×42 minor, ceil7 fills48 from fixed 48×48 minor. Determinant residues98 and43 mod101, verified additionally by integer Bareiss on residue representatives. Integer original tangents lift. Thus all n≥2 and all ranks by deletion/addition.

## 4. Difference δ=2: perfect ranks
N=8n(n+2), D=2n+4, perfect rank r=4n. Assume old perfect span. At special old list r=4n, take every A' coordinate j=1..n and matching first n B' coordinates, four W-pure projected basis vectors in each. Then ̄P_A fills ̄W⊗A', Q_A=0. B' has two remaining empty coordinates n+1,n+2, Q_B≅̄W² dimension8. Choose x_i=0 and y_i=α_i f_{n+1}+β_i f_{n+2}. Derivative on K_V is the isomorphism L. This proves corresponding joint open; intersect with old perfect-rank open. At ε=0 coker8 (interior, Aedge, corner filled; Bedge residual8). Perturbation lemma kills all coker. New rank r+4=4(n+1) is exactly perfect. Thus induction closes.

Base n=2: X=(2,2,2,2,4), N64,D8,pure points8, fixed physical 64×64 determinant79 mod101, independent Bareiss agrees. Consequently for all n≥2, all ranks by deletion/addition.

## 5. Scope and reproducibility
The theorem is an actual new uniform mathematical derivation for three binary factors with two nearly equal large axes, including axes large enough that dense checks would be impractical. It does not cover δ≥3: at large n the required old r may exceed4n, leading to edge-arm relations besides K₀; the proof here should not be applied to that region.

Use earlier `verify_five_factor_equal_axes_seed.py` (reused physical Jacobian and corner checker) and:
```
python3 verify_five_factor_near_equal_axes_seed.py five_factor_near_equal_axes_seed.json
```
Fixed model points, exact minors, independent integer Bareiss and generator/log. SHA:
```
33bcf5499db3885b79074a5170cf2980eaa25f8ae64141ee191cf5b11234888d  verify_five_factor_near_equal_axes_seed.py
cf1dccff4817429288f0eb82104c8c8056d276039a780fad9b285fddf5adb2fd  generate_five_factor_near_equal_axes_seed.py
b0e2ca40d866af323726209c226463831d3567c97d419952f30ad0e4b7ce5387  five_factor_near_equal_axes_seed.json
9414545070b348e0226bccdb32f19fa95c178c2e4d45d821f66811588ef65c7b  five_factor_near_equal_axes_seed.log
```
Lean/H3 not run; proof ready for subsequent formal decomposition as noted in previous equal-axis package.