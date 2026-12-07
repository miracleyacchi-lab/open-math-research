# Reproduction and source scope

2026-12-07 JST. These files were created locally as the literature and
independent-audit contribution to the parent research bundle. Publication
and the bundle's version history are managed by the parent task.

Run from this directory, with Python and NumPy available:

```sh
python -u check_arithmetic.py > arithmetic.log
python -u check_auxiliary_literal.py > auxiliary_literal.log
python -u check_width_one_tail.py > width_one_tail.log
```

The arithmetic result contains exact integer checks for 351134 formats and distinguishes geometric sufficient criteria from merely admissible AOP child budgets. The literal result contains all factors and first-arm products for 28 original partial matrices. Its elimination is exact modular integer elimination; the entries and products used are far below the int64 limit. There are no random-seed retries or first-basis resamples in the saved run.

The width-one and odd-tail audit additionally needs SymPy. Its check
reconstructs the fixed 12-by-12 arm gadget, proves its integer determinant
is one, checks its two-sided inverse, and verifies the three tail identities
symbolically. `WIDTH_ONE_AND_ODD_TAIL_AUDIT.md` records the full independent
review of the width-one border and the prior odd-grid seed. The separate
`NU1_SCHUR_FAMILY_AUDIT.md` reviews the actual shared-mark family-span proof,
including the detector `(49-304*2^h)/11` and its hypotheses.

Exact inherited source copies in `dependencies/` were checked against
their Git blob identifiers:

- `ORIGINAL_GRID_DEFINITIONS.lean`: `673c04b5d83642f872bcde896424ac50edd7ae1e`.
- `UNIFORM_ODD_GRID_ARMS_PROOF.md`: `903041c9b891409b5763a54354e3908e60b0d61e`.
- `UNIVERSAL_WIDTH_TWO_BORDER.md`: `8a13ad2749218954d25d2368d71983664490c57e`.

These are source snapshots, not new Lean compilation or official acceptance
records. The broad scans predate the final tail audit and were not repeated
for that audit.

Primary paper URLs actually opened during this continuation:

1. Abo–Ottaviani–Peterson, arXiv:math/0607191v3, *Induction for secant varieties of Segre varieties*: <https://arxiv.org/pdf/math/0607191>. Relevant locations: Definition 3.2 on printed page 7; Theorem 3.4 on printed page 8; Theorem 3.5 and the fundamental exact sequence on printed page 9. The proof note uses vector dimensions, so AOP projective dimensions are one lower.
2. Friedland, arXiv:0805.3777v5, *On the generic and typical ranks of 3-tensors*: <https://arxiv.org/pdf/0805.3777>. Relevant location: Section 5, equations (5.3) and (5.4), printed page 12. The odd `(3,m,m)` exceptional count is explicitly kept separate.

Additional primary papers were inspected only for alternative routes, and are not inputs to the new lemma:

- Lickteig, *Typical Tensorial Rank*, Linear Algebra and its Applications 69 (1985), 95–120: <https://people.tamu.edu/~jml/lickteig.pdf>.
- Abo–Brambilla–Galuppi–Oneto, arXiv:2406.20057v1, *Non-defectivity of Segre-Veronese varieties*: <https://arxiv.org/pdf/2406.20057>. Its stated all-degree-at-least-three result does not apply to the pure Segre format of degree `(1,1,1)`.

The local proofs of the curvature identities and commutator elimination from the preceding turn are `continuation_coupled_rows/ODD_PARTIAL_RANK.md` and `MIXED_MAP.md`. Their necessary formulas are repeated in the new proof, including the change from `2h` to `2h-1` external points per block.

No exhaustive literature classification or priority claim is made. The
auxiliary-arm theorem addresses first-arm statements at a multiple of the
first-factor dimension. The independently audited width-one theorem closes
both width parities for each odd `a>=7` above the explicit threshold
`(a-2)(a(a-2)-1)/2`. The remaining intermediate odd widths and formal
integration are separate problems.
