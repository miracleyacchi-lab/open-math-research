# Square H2 after the direct witness at (10,16,16)

Use the target in SquareCheck and the same frozen table of 107 profiles. The previous proof removed 17 individual obligations. Index 39 of the resulting 90 is original index 41. Its width is 16, axis 10, rank budget 64. The file Diag2560 contains the same type of exact binary certificate as the preceding three trimmed cases. Ten diagonal points force 400 coordinate entries of an annihilator to be zero. The remaining 54 points contribute 2268 rows. The certificate sweeps 2267 of these, with 2160 successful pivots. Theorem rank2560 uses the lift through integer minors and supplies the bounded-grid witness. It is independent of the Gram test.

Fixed89.iff_left is an equivalence with 89 bounded-grid witnesses. Both the forward and reverse maps preserve the exact pairs. The map pick skips precisely the discharged index. Fixed89.for_width uses the older recurrence to request only those indices usable for a specified width. The least remaining ambient dimension is 2744. The table pending89.csv records the current index, the previous index and the index into the original profiles, all starting at zero.

## Deterministic inverse candidates

The function candidate in Solver1009 stores the augmented matrix row by row in base $2^{48}$. A row update adds the appropriate nonnegative multiple of the pivot row and reduces each coordinate modulo 1009. For $0\le t\le1008+1008^2$,
$$
\left\lfloor 2128329 t /2^{31}\right\rfloor=\lfloor t/1009\rfloor .
$$
The theorem reciprocal proves this scalar identity. Both the product before the shift and the quotient times 1009 fit in their individual lanes. Only ten bits of the shifted result from each lane are retained. Reversal restores pivot order after the last step. An absent pivot yields an empty candidate. Any bad candidate is rejected by the full product test for a positive order.

The proof does not assume correctness of this algorithm. Each returned answer is checked against the original matrix by Product1009. In Decide89, run makes the private candidates and then the common candidate. The conditional implication Fixed89.exact_of_all has one closed Boolean equality as premise. This replaces providing inverse witnesses manually. It does not establish the equality. The initial small three-by-three trial is checked by kernel evaluation.

## Scope of the numerical cross-check

Run89.lean is a separate executable for raw numerical comparisons. It is never imported into a proof. compare89.py builds the normal and common matrices from the original profiles by the earlier gram.py method. It checks inverses by direct multiplication and sends each matrix and the corresponding verified inverse to the Lean program. The latter compares every entry of its own candidate, retaining the full 48-bit lanes. For example, after building Solver1009 with its dependencies on LEAN_PATH, run

```bash
OPENBLAS_NUM_THREADS=1 python3 -B compare89.py 57 53 40
```

Omit the indices to cover all 89 profiles. This comparison evaluates candidate on the supplied matrices. It neither proves that the external matrix construction agrees with the formal one nor evaluates the full expression Fixed89.all in the kernel.

Compile after RowProducts and RepeatAudit, in order Diag2560, Solver1009, Decide89 and DecideAudit. Dependencies on the two existing proofs are explicit.
