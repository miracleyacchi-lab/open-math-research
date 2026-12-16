# An exact tangent certificate by splitting first-axis collisions

## A. Why the augmented matrix is sufficient

Fix any numbers of coordinates a,b,c, labels r, and ordered edges e.
Attach x_t,d_t in the first factor, y_t,z_t in the next two. An edge
(t,s) is allowed only if x_t=x_s. Starting with the literal tangent
matrix at (x,y,z), append one column

    (d_t−d_s) ⊗ y_t ⊗ z_s

for each such edge, with no disjointness requirement. Call the result W.
Theorem ClusterLift.toGrid proves that surjectivity of W over ℂ gives
GridSpan a b c r. The extra columns do not count as additional labels.

Indeed, consider the first factors x_i+u d_i and differentiate the linear
conormal equations at u=0. A constant form F annihilating the original
arms that has a compatible first-order form G must annihilate each new
column: evaluate the two compatible equations for the third arm of t
and the second arm of s on z_s and y_t, respectively. Their difference
is F(d_t−d_s,y_t,z_s)=G(x_t−x_s,y_t,z_s)=0. The values of F on the product
basis therefore form a row annihilating W, hence that row and F vanish.
The previously proved first-order pencil lemma Four.Jet.grid then gives
one actual parameter, the literal tangent span, and the fixed bounded
integer factors required in GridSpan. This argument does not assume
that all formal first-order motions extend to analytic curves.

For data modulo p, choose ordinary integer representatives coordinate by
coordinate. Equality on each edge is preserved over ℤ. The coefficient
identity ClusterLift.wide_map makes the augmented matrix over ℤ reduce
to the stated one modulo p. A modular right inverse yields complex
surjectivity by the nonzero determinant of the lifted product. Applying
the previous argument establishes ClusterLift.of_mod. No arbitrary
vector of a modular kernel is asserted to lift.

## B. A binary right inverse

Each row of the response matrix is encoded in a natural number. Bit j
is the coefficient for product-basis target j. Products of nonzero bits
select a response word and summation modulo 2 is XOR. CollisionWord35
checks both edge indices, the equality of the original first vectors,
the XOR of the two directions, and every coordinate of the paired
middle and third vectors. CollisionChunk35 only replaces a long shift
by two shorter shifts, proving that the resulting bit is unchanged.
Theorems first_eq, bit_extra, matrix_identity and genuine_grid turn
these checks and the exact packed product into the hypotheses of A.

For (4,24,32), the indexed point list contains 53 labels and 138 ordered
edges. The 3,180 genuine tangent columns and 138 derived columns give a
3,072-by-3,318 matrix. Each of the 96 (first,middle) row groups checks
all 32 third coordinates against the respective single-bit targets.
The literal product is the identity on every one of 3,072 target
coordinates, not a test of sampled entries. The grouped proofs split
into 12 small modules and a final conjunction. The generator is not a
trusted part of the proof. The resulting theorem is
GridSpan 4 24 32 53, with 53=⌈3072/58⌉.

## C. Consequence for arbitrary widths

In the arithmetic Paired branch, R=2(b+D)+1. The exact reduction
paired_D_two_iff35 already covers the other three possible pairs at
D≤2 and leaves just the case in B. Its reverse implication, followed
by outside_paired in the complementary branch, proves first_two for
every strict four-row format satisfying R≤2(b+2)+1, without a width
cutoff. Combining this with through_fifteen, every_through_four and
the Paired parity identity proves after_two in both directions.
The residual formula is a reduction, not a nonexistence assertion:
no general claim is made here for D≥3 outside previous sufficient gates.

The finite inputs and their individual leanchecker receipts are pinned by
the FourCollisionRows36 manifest in RECEIPTS.json. Their regeneration
script and point list are in that packet. The arithmetic equivalence is
FourPairedSmallD35 from the Wave35 SmallD packet, not an extra premise.
