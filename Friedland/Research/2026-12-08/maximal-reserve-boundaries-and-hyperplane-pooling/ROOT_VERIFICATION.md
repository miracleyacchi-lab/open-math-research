# Main-researcher verification record

2026-12-08 JST. Original assigned parent:
`Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2`.
Status of that entire parent: **OPEN**.

## Provenance and concurrent work

The starting main commit was `b595734ad19fa1f9a2a4811d6fc5111cd3d101fe`,
with Friedland ledger blob `2e0efa6a7cbb2d24634c51a147186da40df13e4e`.
The full starting ledger was retrieved and indexed: 314 headings and 1025
distinct research links. Relevant dependencies, exact target quantifiers,
historical all-width statements and their stated reductions were read.
The entire archive was not independently reproved, and historical certificate
suites were not rerun unless explicitly listed below.

Before packaging, main `004b32a37e1d3d1fd5bd98fedc8a6775518f9289` had ledger
blob `abc02f3fccb7596a2e961816614f105711194afe`. Its contents preserve the
entire starting ledger and append the dense-normal-plane development. That
source was retrieved and read. Its stronger earlier normal-restriction endpoint
dependency was then retrieved for comparison, and is recorded in the separate
concurrent update. Publication must append to the then-current ledger and use
an expected-head, nonforced update, preserving unrelated concurrent research.

## Mathematical checks completed by the main researcher

- Read and checked the all-odd detector argument, actual overflow equations,
  all incidence rank strata, common-mixed-parameter intersection, reserve
  completion, and the distinction between gamma rows and rho guaranteed ranks.
- Derived and checked the actual star-core dimension, boundary width, critical
  slack, same-parity endpoint and one-width bridge endpoint. Read the full
  inherited one-width construction, including its point budget.
- Checked the generalized Borel argument on the projective Grassmannian, in
  particular the rank `min(rho, dim S)` when the final residual is small.
- Checked the original tangent reconstruction and the bounded-factor passage
  through a nonzero original Jacobian minor of degree at most twice the target
  dimension. Fixed factors precede the arbitrary target tensor.
- Read the hyperplane proof, one-probe normal-batch proof, fixed-pair dominance
  obstruction, and independent reviews. Kept marked-column independence and
  actual-plane dominance as explicit hypotheses.
- Compared earlier all-width project statements for every even a>=4 and
  a=7,9,11,13. The present boundary examples in those dimensions are not counted
  as additional coverage. These historical mathematical/computer-assisted
  proofs are not relabelled as new geometric Lean verification.

## Executed controls and independent audits

| Item | Main researcher | Independent author/reviewer evidence |
|---|---|---|
| 398 exact finite boundary minors | Generator rerun, all PASS | Every seed, selected rows, determinant and factor/matrix hash replayed by separate audit driver |
| 12 original radial/mixed boundary systems | Rerun, all PASS | Author's checker independently solves radial equations before forming the actual mixed matrix |
| 8 pure-C/adjacent original-equation systems | Rerun, all PASS | Other author uses unchanged pinned engine; no Schur formula input |
| 505 boundary arithmetic dimensions | Derived formulas and executed script, PASS | Two independent reviews of exact endpoint inequalities |
| Hyperplane pooling | Proof, code scope and result record read; suite not rerun | 46 systems/650 reduced prefixes, 10 systems/100 literal prefixes, 500 arithmetic controls; independent mathematical review |
| One-probe normal batches | Proof and result record read; suite not rerun | 220 actual systems/758 ranks/20 first-order controls |
| Fixed-pair dimension obstruction | 1000 width controls rerun, PASS | Independent review of general dimension bound and exact example |

The 398 finite minors are part of a finite-base proof. The larger-dimensional
statement is justified by the symbolic argument, not extrapolation. The other
finite systems are implementation/formula controls rather than proofs of
unbounded quantifiers. All failed specializations reported by the authors are
retained in their records; the hyperplane suite has one, the boundary and
normal-batch suites have none.

Each independent review targets an explicit SHA256. Those component files
remain unchanged in the final archive; `REVIEW_LOCKS.json` and the verifier
check the targets. The combined proof embeds the exact bytes of these
components with separate provenance headers. File-integrity checks are not
represented as theorem verification.

## Primary literature and remaining gaps

The primary-source audit records exact sources, versions, theorem hypotheses
and what they do or do not imply. The updated Jagiełła–Jelisiejew source is
v3, dated 2026-09-19. The main researcher reopened the original Friedland paper,
Abo–Ottaviani–Peterson, Milne's Borel theorem, Blomenhofer–Casarotti,
Bruzda–Friedland–Życzkowski, the current concise-secant paper, and the current
Formal Conjectures statement. Other comparisons made by the literature
reviewer are identified in that audit. No exhaustive bibliography or priority
claim is made.

The main remaining square coverage issue is the still-uncovered set of widths
for unbounded odd a>=15, after taking the union of prior all-width axes, prior
tails, current bands and other recorded constructions. The all-odd boundary
theorem does not fill every width m>=a. The original joint mixed-arm problem
with dependent marked columns, critical-count changes outside the proved
bands, and geometric Lean formalization remain unresolved.
