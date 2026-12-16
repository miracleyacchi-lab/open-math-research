# First genuine positive paired deficit: an exact tangent certificate

The prior reduction `outside_paired` proves every strict four-row case
outside the arithmetic predicate `Paired`. Write
b = k + D + 1, m = b + D, c = m + 1 + l. In the paired branch,
D+3 ≤ k, 0 < δ ≤ D, k l = m (D+2) + δ, 2δ + l ≤ 3D+3.
For b ≤ 15 these constraints force 1 ≤ D ≤ 5 and 4 ≤ k ≤ 13.
Once D,k are fixed the remaining conditions are linear. The Lean
lemma `first_deficits` checks the 50 linear branches and deduces the
list (b,c) = (10,20), (12,18), (13,26). It does not assert any rank.

At (b,c) = (10,20), R = 25, D = 2, k = l = 7 and δ = 1.
One cannot simply apply the complementary nonpositive deficit theorem.
Instead take the 25 ternary factor triples in `Paired4_10_20.json`.
For a factor triple (x,y,z) the tangent columns are precisely

    e_i ⊗ y ⊗ z,  x ⊗ e_j ⊗ z,  x ⊗ y ⊗ e_k.

The resulting 800 by 850 matrix A admits the packed 850 by 800
response matrix B supplied in `Paired4_10_20Data.lean`. Each packed
word stores the coordinates equal to 1 and 2 on separate bit planes.
The proofs `plane0` through `plane3` evaluate the corresponding
rows of AB to the appropriate words of the identity. The last plane
is split into ten second-coordinate lemmas for bounded memory.
`checked_of_each` combines the four proofs; the pre-existing
`Ternary.matrix_identity` decodes this into the genuine equality
AB = I over GF(3). The pre-existing `Ternary.ternary_grid` transfers
surjectivity to the official integer-grid target with the original
fixed factors and expected rank. The Python search is not trusted.

Combining this case with the arithmetic list and `outside_paired`
gives `through_eleven` and `small_except_two`. This is not an
extrapolation of finite rank computations to larger dimensions.
