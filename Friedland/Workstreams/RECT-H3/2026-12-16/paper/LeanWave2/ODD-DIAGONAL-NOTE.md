# Odd diagonal by two-row stabilization (paper argument, not a Lean theorem)

Let A,B,C have dimensions a,b,c, with b odd ≥3, a odd ≥1,
c=a+b−2 and r=(ab+1)/2. Assume r actual rank-one tangents span
A⊗B⊗C for some factors over ℂ. Then r+b actual tangents span
(A⊕P)⊗B⊗(C⊕D), dim P=dim D=2.

## Shared elementary test

Fix distinct slopes s_j, j=1,…,b and lines ℓ_j=⟨(1,s_j)⟩ in a
two-plane U. For any a-space V, choose r pairs (v_i,y_i) in V×B.
Consider the map from r copies of U to V⊗B,
   
    (u_i) ↦ ∑_j [∑_i (u_i,2 − s_j u_i,1) y_i,j v_i] ⊗ e_j.

This is onto for some pairs. Split V into (a−1)/2 planes and a line.
Per plane, use the b edges of a b-cycle. On edge j→j+1 use
y=e_j+e_{j+1}, v=(1,s_j) in that plane. The two endpoint scalar
values of u are independently assignable since slopes differ. At each
vertex the two incident v's span the plane. On the remaining line use
(b−1)/2 disjoint pairs of vertices and the one remaining singleton,
each with y the sum of its vertex basis vectors and v the line generator.
The same interpolation covers the line. Count: b(a−1)/2+(b+1)/2=r.

## Stabilization

Old labels have x_i in A, with y_i in B and z_i in C⊕D; new labels
j=1,…,b have first factor p_j=(1,s_j) in P and free y'_j,z'_j.
Velocity coordinates split **disjointly** by target A versus P: the
first-axis velocities split componentwise, while old B,C⊕D velocities
only hit A and new ones only hit P.

For the P-target, identify C⊕D with B⊕V, dim V=a. Specialize
y'_j=e_j and z'_j=e_j in the B core. Mod out by the new third-arm
velocities: in B-row j this amounts to applying (−s_j,1) to P.
On the B core the projected array is filled off diagonal by the new
second-arm velocities (coefficient s_h−s_j in column h≠j), and on
the diagonal by the new first-arm velocities. In the V columns, take
the old pairs (z_i,y_i) from the shared test, supported on V in the
third factor. Their first-arm velocities fill the remaining quotient.
Thus the P-slot rank test is nonempty.

For the A-target, specialize old z_i to C and new z'_j to D with
coordinates (1,s_j), y'_j=e_j. The C core is covered by the assumed
old witness. The D block, modulo the new first-arm velocities
A⊗e_j⊗ℓ_j, requires precisely the shared test with V=A and the old
pairs (x_i,y_i); the input u_i now consists of their D velocities.
These two conditions on the old factors are separately nonempty rank
opens, hence simultaneously nonempty: choose one nonzero maximal
minor for each, and use that the product of nonzero polynomials over
ℂ is nonzero and cannot vanish everywhere. The C and D velocities
used here are disjoint. Thus the A-slot rank test is nonempty.

The A-slot and P-slot tests themselves are open rank conditions in the
**same** affine space of old and new factors, with p_j fixed. Their
specializations need not agree: the same product-of-minors argument
gives factors satisfying both. Since their velocity coordinates split
as above, the full tangent map is onto at those factors.

## Base and range

For (a,b,c,r)=(1,3,2,2), take x=1 and z_1,z_2 a basis. The B
velocities alone span. Grow the first axis by two repeatedly, keeping
the second axis 3, until reaching the desired odd b. Interchange the
first two axes, then grow the first from 3 to the desired odd a≥3.
The rank remains (ab+1)/2 and c=a+b−2 throughout. This argument
includes (5,5,8) and (7,7,12), without numerical exceptions. At the
official dimensions the already checked bounded-grid bridge applies.
