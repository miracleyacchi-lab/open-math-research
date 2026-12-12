# Linear Hall–Rado — RECT-H2 stage 11

Original source: 206ad431a75f4703acdeecdc1884b18822918bd3, §3.2 and canonical paper §5. Base 2920c993f22e09966e8bf5bec1d9c851c0307c0d.

LinearRado.lean formalizes the general representative theorem used in the original diagonal completion. It follows the original induction: if a nonempty proper subset is tight, choose its representatives and pass to the quotient by its actual sum; otherwise select one nonzero vector and quotient by its line, using strict slack for every nonempty subset of the remaining labels. The quotient rank inequality uses the previously checked CastlingIdentity.fixed_rank_identity. Representatives in the quotient are lifted, and independence is proved by applying the quotient to the original linear combination, then eliminating the first block.

This is a source candidate pending strict GitHub CI, not a verified theorem yet. The dummy-space variant, geometric symmetry/support bounds, generic chart compatibility, structured rank and final unconditional H2 still require connection. No weakening of the official target and no official submission. Square workstream untouched.
