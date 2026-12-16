# Strict four-row coverage through second dimension 15

Use `Four.PairedArithmetic.first_paired`, already proved for all
b ≤ 15. The only possible arithmetic remainders are (10,20), (12,18),
(13,26). The first was proved by `Ternary.Paired4_10_20.exact_grid`.
Here we prove the other two. In particular this is not a closure
by the ordinary interpolation branch: the two new dimensions actually
satisfy `Paired`, by `positive_second` and `positive_third`.

| (a,b,c) | R | D | k | l | δ | tangent matrix shape |
|---|---:|---:|---:|---:|---:|---:|
| (4,12,18) | 27 | 1 | 10 | 4 | 1 | 864 × 918 |
| (4,13,26) | 33 | 3 | 9 | 9 | 1 | 1352 × 1419 |

For each shape the stored factor triples and bit-packed response
matrix B are over GF(3). With A the literal tangent matrix, its
columns for the label (x,y,z) are the three families
eᵢ ⊗ y ⊗ z, x ⊗ eⱼ ⊗ z and x ⊗ y ⊗ eₖ.
`PackedGF3.block` computes the contribution of those three families
to a packed row of AB. A row is checked simultaneously against
every column of the corresponding row of the identity. The proof
is partitioned by first coordinates, and within each module by
second coordinates, to keep elaboration and replay memory bounded.
This is a checked equality AB = I, not a numerical rank estimate.

The existing declarations `Ternary.checked_of_each` and
`Ternary.ternary_grid` assemble the rows and pass the exact right
inverse through the verified modular tangent-to-grid theorem.
The equality is verified in Lean using the concrete literals; Python
is used to source the fixed factors and inverse, not trusted for any
proof. In particular no auxiliary rank assumption appears.

For any strict (4,b,c), b ≤ 15, apply `outside_paired` if its
arithmetic hypothesis holds. Otherwise the list proved by
`first_paired` is exhaustive and the three genuine grid theorems
apply at their own exact dimensions. This is `through_fifteen`.
The resulting `after_fifteen` equivalence confines further
four-row work to actual paired instances with b ≥ 16. It does not
imply that every such instance is open or that a finite range can
replace an unbounded quantifier.
