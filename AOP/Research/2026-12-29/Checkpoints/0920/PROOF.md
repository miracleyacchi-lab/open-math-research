# Exact all A/B auxiliary counts for aligned four-ordinary (3,3,C), C≥4

2027-01-01 JST. Complete actual rank classification for t=4, no C-direction aux, arbitrary C>=4 and ANY nonnegative A/B auxiliary counts. Finite bounded kernel of 32 physical direction-type patterns, not format/rank scan. No general AOP completeness claim.

## 1. Statement and actual ordinary conormal

Vector format (3,3,C), C>=4, t=4 ordinary full tangent marks, u A-direction and v B-direction actual auxiliary fibers, w=0. Put a=u+v.
- C>=6: exact generic rank = min(9C,4(C+4)+3a).
- C=4: exact corank = (4−2a)_+.
- C=5: a=0,1 exact corank9−3a; a>=2 exact corank (7−2a)_+.
Thus true C4/5 marked exceptional profiles preserved, not declared expected.
Align four ordinary actual A,B projective frames (first3 basis lines, fourth sum) independently by GL, nonzero representative scales irrelevant. Independent ordinary z_i into first4 C basis axes. As in previous aligned-frame exact theorem, ordinary conormal:
- First4 ordinary slices restricted to skew line with cross-product vector along x_i; symmetric killed, dim1 each.
- Each free slice belongs to R={3×3 matrices with diagonal zero, sum all entries zero}, dim5=skew3⊕symmetric2. Basis E_{ij}−E_{21} for five offdiag cells except (2,1), indices 0-based. All slices independent actual conditions. D0=4+5(C−4)=5C−16, ordinary raw expected rank exact.

## 2. Actual first aux on each free slice gives rank3

For an aux at a single free basis coordinate, generic fixed test y (type A) or x (B) gives contraction R→C³ (matrix times vector or row contraction). Skew component gives 2D image v^perp; nonzero symmetric subspace gives quadratic self-evaluation v^T M_sym v not identically zero as polynomial in v, so generic test has some output outside v^perp. Thus rank3, residual R_i dim2. Its skew subspace exactly line cross matrix with axis along chosen initial test line y_i, symmetric projection dim1 nonzero: scalar self constraint on dim2 symmetric space rank1, any such symmetric matrix can cancel its perpendicular contraction via skew. 
If a<=F=C−4, assign distinct free coords, each actual rank3. If a>F, assign first F labels of their actual types one per free coord; each residual 2D as above plus 4 ordinary skew scalar slices.

## 3. Fixed triple free-slice exact kernel, every A/B pattern

For any three free coords, before their three initial aux have R^3 dim15. Three initial actual marks one per coord and two further actual marks supported in triple give full rank15 for EVERY ordered type pattern (5 bits, 32 fixed inputs), stored physical integer test vectors and C weights. Matrix literal conormal: columns coefficient bases E_ij−E_21 in each 3 slices, rows contraction coordinates of M(z)T for A, T^T M(z) for B. First three C weights basis; last two general. All32 actual matrices exact integer determinant nonzero; independent verifier reconstructs integer matrices from factors, checks full determinants and GF1009 prefix9,12,15. Thus every completed triple adds6 rank in two further aux, each rank3. A partial triple can use first extra mark and conceptually any type completion solely to witness prefix, no unused constraints. Actual type pattern (including initial three) unrestricted. Nonempty rank polynomial open for each choose same fixed actual ordinary R; because triples disjoint slices, intersect with generic initial charts.

## 4. Reserved k free slices consume ordinary scalar slices; all prefixes

If C>=6 then F=C−4>=2. Choose k∈{2,3,4} congruent F mod3, k<=F; partition F−k into triples (completed triple blocks as above). Reserve k free slices and 4 ordinary scalar slices. Pair each reserved free slice i with one DISTINCT ordinary slice j, one extra aux with z=e_i+e_j. Its actual test vector y generic, either A or B direction.
Free residual R_i has skew axis y_i and one M0 with nonzero symmetric part. Ordinary scalar slice j skew axis x_j. Choose initial y_i generic not parallel x_j; then y with y,y_i,x_j independent and y^T M0 y≠0 (nonempty intersection). Contraction of M0 has nonzero self component outside y^perp; contractions of skew axes y_i,x_j independent inside y^perp (cross with y, signs immaterial). Thus one literal pure aux on sum of coords gives rank3 on their 2+1 variables, kills them all. No other slices touched. These polynomial conditions nonempty in own initial+extra vectors; different reserved free slices and ordinary axes distinct; compatible with triple seeds, shared ordinary alignment fixed. 
After k reserved pair marks, 4−k<=2 ordinary scalar skew modes remain; if2, one mark on sum coords with target line outside both axis span kills2 (distinct axes); if1, one basis mark with distinct target line kills1; if0 none. All actual types valid. 
Order first F initial marks (3 each), completed triple extra blocks (2 each rank3), reserved pair marks rank3, then possible last rank1/2. Single physical ordered list, every prefix full rank3 until final remainder. For any u,v assign actual labels to used prefix of their types; triple kernels cover all patterns, reserved/final both types. Future unused conceptual labels choose arbitrary completion for prefix proof, do not impose their constraints. If a<F use initial prefix alone. If a beyond saturation append. Thus nonzero actual minors witness generic rank matching raw upper/ambient. No independent per-slice x swap across same label.

## 5. C4/5 exact special cases and sources

C4 D_sym=2C−8=0, exact aligned high-aux theorem applies all a, corank(3C−8−2a)_+=(4−2a)_+. C5 F=1, a0 ordinary corank9; a1 first aux §2 corank6. For a>=2 prior exact high-aux threshold2 met, corank(15−8−2a)_+=(7−2a)_+, including actual rank44 at a3. 
Earlier aligned ternary high-aux exact source SHA efdef1b46ca59ff8cb11adfef3c250bd92bb81d0defd2bc3fe2f059b3cc8bb99; skew upper SHA6fb71f7003fe1575c419518bb4ea6d9e26e1abaec921c925824e46d32be0ce6b. New 32 fixed physical kernels exact certificates; all type patterns verified, explicit support and basis. No inference t≠4, C<4, w>0 or arbitrary min≥4. Independent audit required. No H3/Lean.

