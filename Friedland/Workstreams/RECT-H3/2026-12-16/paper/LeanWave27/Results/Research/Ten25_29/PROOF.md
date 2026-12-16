# A first-axis-10 seed by five-character interpolation (M/C, not Lean)

Format (10,25,29), critical rank ceil(7250/62)=117. The program uses the
field F_11, the primitive fifth root 3, and diagonal actions on the
three factors with weights equal to the index modulo 5. Coordinate
(i,j,k) then has weight (i+j+k) modulo 5. Each of the five character
spaces has dimension 1450 because the first axis has two entries at
each weight.

Choose 23 three-factor points with coordinates given in the program
by the unsigned 64-bit recurrence from seed 1. Use the full five-point
orbit of each. The two additional points have both first and second
factors supported at weight zero and third factors respectively
supported at weights zero and one. These two points are projectively
fixed, so their genuine tangent spaces are invariant and need no
extra labels. There are 23*5+2=117 labels.

For a multilinear tangent generator g at any of the first 23 points,
its orbit spans precisely the span of its five character projections:
the inverse Fourier formula is
  P_h(g) = (1/5) sum_{j=0}^4 3^(-jh) D^j(g),
where D is the diagonal action on the ambient tensor coordinates.
D^j sends the tangent subspace at a point to the tangent at its orbit
point. On the two fixed points each generator has at most one
character, so restricting these generators to the character coordinates
preserves their contributions. Consequently the generated rows in
each block are actual projected tangent rows, and simultaneous full
row-space coverage of the five blocks yields full ambient coverage.

For each character, the verification code constructs all literal
tangent-generator rows supported on its coordinate list and performs
exact Gaussian elimination in F_11. The five ranks at seed 1 are
1450,1450,1450,1450,1450. The integer representative of the full
orbit-factor configuration therefore gives an integer tangent
Jacobian with a nonzero full-size minor modulo 11, hence also over C.
Even all the integer representatives are already in the official
range [0,2*7250]. This is an M argument relying on a C replay of the
actual five finite ranks. The rank tests and this orbit bridge are
not yet verified by Lean; do not delete an item from a checked Lean
roster on the basis of this packet.

## Smaller independent certificate: ten 725-column blocks

`orbit10.cpp` instead uses generator 2 of order 10 in F_11.
It chooses 11 full orbits, one orbit of size at most 5 (all its factor
coordinates have even weight) and two projectively fixed labels. These
give 110+5+2=117 labels, padding repeated labels if necessary. Since the
first axis lists every character once, each block has dimension 725.
The same character projection proof works for the partial orbit:
the stabilizer preserves its tangent space, so applying all ten group
elements does not require any additional base points. Seed 3 gives
ten ranks equal to 725, all through independently determined assignments.
This reduces the largest field check by half and still does not provide
a Lean kernel certificate.
