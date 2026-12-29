# Six-factor complete near-equal families: four binary modes, equal or gap-one large axes

**Theorem.** For all integer n≥2 and δ∈{0,1}, X_n=(P¹)^4×P^{n−1}×P^{n+δ−1} has all secants of expected dimension. Together with SIX_FACTOR_GAP2_PROOF.md and the general parity perfect-gap theorem (δ=3), this determines all ranks for four binary modes and two large modes with dimension gap ≤3, all n≥2. For n=1 omit the trivial factor: δ0 is the known four-binary exceptional case; δ1 is five binaries, CGG all-rank; δ2 is previously certified (2,2,2,2,3); δ3 follows the perfect-gap theorem. No unrestricted AOP or priority claim.

## 1. Stable arithmetic and fixed parity relation geometry
W=(C²)^⊗4 dim16, U the span of eight even pure coordinate words, Q=W/U odd coordinate space dim8. Each corner tangent T_v is radial w_v and its four odd neighbors. All eight T_v span W and T_v∩U=Cw_v. The genuine corner T_v-sum kernel K0 dimension24 is isomorphic to K_V={(z_v∈V_v):Σ z_v=0}, V_v span of its four odd neighbors. For distinct θ_v the moments M_j=Σ_v θ_v^j z_v for j=1,2,3 give isomorphism K_V→Q³ by the four-neighbor Vandermonde with degrees0..3 in each odd row. This is the previously independently audited parity theorem, no numerical corner seed.

For δ0: N=16n²,D=2n+3,r0=8n−12, N−r0D=36. Stable critical pair (r0,r0+1) for n≥17 (D>36).
For δ1: N=16n(n+1),D=2n+4,r0=8n−8, N−r0D=32. Stable pair for n≥15 (D>32).

## 2. Actual stable lower and upper simultaneous-motion induction
Embed A_n,B_{n+δ} in one-larger spaces. Old points in interior; their expanded tangents include true old interior and separate radial spans P_A,P_B in edge blocks. Add eight physical corner even owners, filling corner W and adding U⊗A_n,U⊗B_{n+δ}. Remaining edge quotients are Q_A=(Q⊗A_n)/̄P_A and Q_B=(Q⊗B_{n+δ})/̄P_B. K0 is a genuine relation in the corner T_v columns. Moving the actual corner physical factors to a_++ε x_v, b_++ε y_v has induced derivative on K0 given by the same summed moments into the *true* edge quotients. This block identity and first-order rank lemma were proved in previous five/six-factor packages (mathematical Schur complement of an initial invertible rank block).

**δ0 lower special cross witness.** Put eight odd-coordinate basis W pure vectors at each matching first n−3 coordinate pair of A,B. Then choose twelve W-pure vectors u1,...,u12 whose every eight projected to Q are independent (projected cone spans Q, finite nonempty opens simultaneous). A-coordinate n−2 gets u1..8, n−1 gets u9..12, n empty; B-coordinate n−2 gets u5..12, n−1 gets u1..4, n empty. Exactly 8(n−3)+12=8n−12 old marks; these are the same actual W-pure marks with those A,B assignments. L_A=span(last4 projected u), L_B=span(first4) complementary in Q. Both projected edge ranks r0. Thus each edge residual is Q⊕Q/L_{A or B}, dim12. Move the corner A-factors by x_v=θ_v e_n+θ_v³ e_{n−1} and B-factors by y_v=θ_v² f_n+θ_v³ f_{n−1}. Edge derivative map is (M1,M3 mod L_A,M2,M3 mod L_B), isomorphism onto edge dimensions12+12.

**δ1 lower special cross witness.** Put all eight projected odd-coordinate basis W pure marks at each matching first n−1 axis coordinate pair. Exactly r0=8n−8. Remaining edge quotient Q_A=Q at A-coordinate n, Q_B=Q² at B coords n,n+1. Use x_v=θ_v e_n, y_v=θ_v² f_n+θ_v³ f_{n+1}. Edge derivative is moment isomorphism onto8+16=24 dimensions.

**Upper for either gap.** Append one old pure point to the special cross witness with projection nonzero in both edge quotients. δ0 choose projected W pure outside both L_A,L_B, assign A and B partial coords; δ1 choose projected W pure nonzero, assign omitted A and one omitted B coord. Each quotient loses exactly one dimension, and the derivative is composition of the lower isomorphism with these quotient maps, hence rank22. This special witness need not itself satisfy old interior rank.

For either gap, the correct old projected edge ranks and derivative surjectivity are nonvanishing minors on the same irreducible product of old actual point factor variables; the special witnesses establish nonemptiness. Intersect with the genuine old interior-rank open from induction. Lower list old rank N−R (R=36 or32), enlarged corner span full and two edge quotients total24, ε=0 coker R+24. K0 derivative injective rank24 gives new rank N_new−R, exact nominal independent r0+8 points. Upper old interior fully filled, remaining edges total22, K0 derivative surj rank22 gives new full ambient. New point counts advance by8, exactly the new stable pair. Polynomial perturbation establishes some finite nonzero ε, not only formal limit. This proves both stable ranks for all n beyond the exact stable seeds below.

## 3. Finite true critical seeds
All n=2..17 (δ0) and n=2..15 (δ1) were exactly verified through literal physical integer factor points, modulo101. The lists use actual upper critical point counts; the prefix actual lower count is verified in the same fixed pivot order. Thirty certificates, no failures. With selected square full-rank minor, fixed row order, optional fixed selected columns, and recorded pivots, independent integer-only 64-column blocked elimination verifies both determinant residues. Signed16 factors remain safe (residues≤100 and single product≤10000), signed32 block dot sums≤640000. Candidate generation uses bounded FP32 dot sums, which are exactly representable at this bound, but the accepted evidence is the separate pure-integer block replay. All original literal physical factors are U8 base64 (full flattened factor values, no seed dependency); row permutations/optional columns LE16 base64; pivot U8 base64. The verification code decodes and validates all shapes and prefix lower columns before exact integer elimination. Nonzero mod101 determinants lift to the original characteristic-zero tangent rank. No finite outputs are used to infer arbitrary large widths except through §2 mathematical induction.

Largest δ0 n17: floor124, affine rank4588, determinant32; ceil125, affine rank4624, determinant9. Independent pure-int32 replay30.34 seconds. δ1 n15: floor112, rank3808, det59; ceil113, rank3840, det51, replay23.23 seconds. All smaller-width residues and exact outputs are recorded in six_factor_gap01.log. For n≥2 every width now covered, and n1 cases noted above.

## 4. Reproduction, data custody

```
python3 verify_six_factor_gap01.py six_factor_gap0_n*.json six_factor_gap1_n*.json
```
Fixed verifier has no generation search and no floating-point elimination. `generate_six_factor_gap01.py n gap` reconstructs candidate if needed, but verification only uses literal files. Data split into nine custody bundles in agent note transfer; every literal individual JSON and source has SHA256:
```
91f36b46a76985a0da6933f5e6d879a3da1a9f8caeee07a8a8b0510f5e1de494  verify_six_factor_gap01.py
8a9111ca95c420ae4ca064e7f587781e5f32154fbba49b5781f7def4c00b64a3  generate_six_factor_gap01.py
d98e298189fc80aac320236eccbdc08c9dce769b151e802aed8900f86986853f  six_factor_gap01.log
c6c5609237c1ed2d2a1537acbb6b2d75c3f0b214b794fedd23654341f6e60e4c  six_factor_gap0_n2.json
287748a8215060cfa42a511e9fece2ab0cb5f8947bae910da92d0a69ec9d153e  six_factor_gap0_n3.json
0cd391245ce5d3749f4fc7dd6de109ba22a40149e7bfbd477517ae51d98e01b4  six_factor_gap0_n4.json
a45bb3bfefff496512aab861126a5f2b383fc387bec21d350243972f6ff33494  six_factor_gap0_n5.json
5b015b0954fb894735ce64e0bbd3a3ca2a5278405eb32ad76d6284b1b04226cd  six_factor_gap0_n6.json
2f83003580436b73be65c3dba4ea5bf0dbda819b5cf9f331b929d05b054a7648  six_factor_gap0_n7.json
0d37d1b4026270d36ca6f47c018afb72016ee0a6cf9820bc399978527077ec0c  six_factor_gap0_n8.json
bb42aab0fedd91d7433c96ef5acc45c8ae77db8d6e015126c65612f061617ed8  six_factor_gap0_n9.json
47b9384cc2a2f20192108ab846bece6abe4f2a1b92735189f26aa300abc04d79  six_factor_gap0_n10.json
adea6dc0229ba883d964d99b3ecb62e0208155ad10ed0f796db11b8f299311fe  six_factor_gap0_n11.json
915cc17e5c0179b184ecdbd83b8c6e46b991a2971447df4942472ef7158622f7  six_factor_gap0_n12.json
72999fe5df5040e19449eefa4280904911624e5c7fac555477c87ffe40f4ed39  six_factor_gap0_n13.json
15e430acea5128ce9de789abf883f68bea5671fab07a7ae53257e61c88c5d18d  six_factor_gap0_n14.json
7d9648fed9f5e8131ddee811a57058a020ab7759615da4f9a112b0946970fbf3  six_factor_gap0_n15.json
76db17068a63d0ed9e50cd41a02f2b0f01f024f12a5215f38c86d1116198d3f7  six_factor_gap0_n16.json
45041b036a330334c10b97523e182984dd585787ec6c79239e30a6d59d13d0dd  six_factor_gap0_n17.json
35b279a7ade6e9948d3c3109806a3719fab99aff7850a949b02967ae82c2b52e  six_factor_gap1_n2.json
9daf46f0eab95a664d6e450806217c87c5993a6fd7c2c115967fc499f10e6118  six_factor_gap1_n3.json
011fab2c3cf4f8d309c3d4832ae0bbf6b9b76b052b62bc99e689b77ab3afb1b6  six_factor_gap1_n4.json
bb5ce3e6b48354fb24dc451b888bc866c4898de9946c0fe0bac76e3a0172b30b  six_factor_gap1_n5.json
b96fedca93fbdb07fb825b6b3213c3b819798ff699925fda41ddcb1ead6377bb  six_factor_gap1_n6.json
feb7c5eeba60d4cc25e7b1e2b244aa4b99fdfe9347cdf0981625ce3102735493  six_factor_gap1_n7.json
3690ba340800610c99711dee64a30a52fec19b51a4ce37804bae0b5c29d9735e  six_factor_gap1_n8.json
8a027dfc21602203befd2fd1796c750410c822d2b5d0b6213086c6215d5f2df0  six_factor_gap1_n9.json
6ecf10ec019781622aca319cfb52a639e3e28b9c1caccf8726b81d00dee87c6b  six_factor_gap1_n10.json
0cd8c0d3d8b8d8160d4d2e8180000f87910b2eaf02576043ed1498e8ae552595  six_factor_gap1_n11.json
cf55667027aa2ea857d3cfc0a52cbadb615329ceab4c7b936748886e6018657d  six_factor_gap1_n12.json
f542111c9c6095aba67c47b0bab01e984c6fb1c0daeac20290edabaca525dc50  six_factor_gap1_n13.json
d1094bba92a4095ebef2354c0ea6d19e0e318370ae5b4ec6c7756f781f9130e0  six_factor_gap1_n14.json
faf9f912eed9055e861bc75b847809e2a96855d43af850d1425bb6712b1bb25a  six_factor_gap1_n15.json
```
No H3 Lean execution, no official submission, no claim beyond precise equal/gap-one families and previously proved neighboring gaps.