# Literature, inherited project sources, and scope of the new continuation

Checked 2026-12-08 JST. The research target remains the assigned square-family
parent, not an unaccepted downstream reduction or a claim about every tensor
format. The start snapshot and ledger blob are in `START.json`.

## Public primary sources checked

| Source | Specific role here | What it does not certify |
|---|---|---|
| Shmuel Friedland, *On the generic and typical ranks of 3-tensors*, arXiv:0805.3777v5, Theorem 3.4, Corollary 3.7, Conjecture 5.1. <https://arxiv.org/pdf/0805.3777v5> | Original conjecture, tangent-span characterization of generic rank, and critical dimension lower bound. | The new project detector or deformation arguments. |
| Hirotachi Abo, Giorgio Ottaviani, Chris Peterson, *Induction for secant varieties of Segre varieties*, arXiv:math/0607191v3, Sections 2--3. <https://arxiv.org/pdf/math/0607191v3> | Prior framework for full and partial tangent spaces, specialization and inductive gluing. | An automatic solution of the actual mixed-arm relative-position problem. |
| J. S. Milne, *Algebraic Groups*, corrected 2022 text, Corollary 17.3. <https://www.jmilne.org/math/Books/iAG2022.pdf> | Borel fixed point for the nonempty complete bad-plane locus under a smooth connected solvable group. | The actual lower-ideal detector minors, whose nonvanishing must be proved separately. |
| The Stacks Project, tags 01WC and 01W0. <https://stacks.math.columbia.edu/tag/01WC>, <https://stacks.math.columbia.edu/tag/01W0> | A projective morphism is proper; proper morphisms are universally closed. These give the closed image of the relative bad-plane incidence. | The full detector premise at a fixed mixed tuple. |
| Jakub Jagiella and Joachim Jelisiejew, *Unrestrictions and concise secant varieties*, arXiv:2604.24879v3, Section 1.5.2. <https://arxiv.org/html/2604.24879v3> | Current public context: the broader Segre nondefectivity classification is still described as open in general. The versioned v3 text was checked, not just an older search snippet. | A proof that every narrower Friedland formulation has the same status, or a priority claim for the current project result. |

The new mathematical argument is supplied in the current proof files; it is
not attributed to these sources as if they had already proved it. No claim
of an exhaustive worldwide literature review or publication priority is made.

## Inherited source graph

The previous continuation's 40 pinned source copies are preserved unchanged
under `prior_sources/`, including its original source commits and Git blobs.
The current projective-pencil proof and checking code, the exact-border
proof, the shared-core calculation, and the actual mixed-arm sources are
also retained with their exact provenance. `SOURCE_MANIFEST.json` normalizes
all of these records. `HISTORY_INDEX.md` indexes the current starting ledger;
`sources/PRIOR_HISTORY_INDEX.md` retains the earlier full index unchanged.
An index records discovery/provenance and does not constitute an independent
reproof of every linked item.

The direct dependencies of the main new tail are the literal extended-core
equations, the old efficient nu1/nu3 full-surplus detectors, their Borel
criterion, the new openness transfer, and exact critical-count arithmetic.
The sharper bound additionally uses the new full-star and one-overflow
detectors and the prior exact width-one border. The mixed-pencil workstream
is separately scoped and is not a hidden hypothesis in the new tail theorem.

## Corrections to the interpretation of older bounds

The old fixed-support core capacity inequalities and star-core deficit remain
valid on their stated restricted families. The new properness argument shows
that final mixed points may be moved outside those support restrictions while
preserving universal actual-head detection. The old reserve cost is therefore
not an obstruction to the unrestricted construction.

The previous rho-row detector has not been relabeled as a gamma-row theorem.
The extra star-face analysis, the exact high-degree formulas, and the new
incidence proof establish the larger gamma statement before it is transferred.

The general mixed-arm relative-position statement remains unproved. The new
coefficient-wedge and polynomial-pencil criteria retain the actual shared
entries and are exact equivalences, not an assumed Grassmannian dominance
result. A successful finite fixture is explicitly marked as a finite control.

## Verification and remaining problem

The current theorem is a paper proof with exact computational controls and
independent agent reviews of hash-pinned texts. No geometric Lean proof was
compiled this turn, and no formal submission was made. Existing arithmetic
CI or earlier accepted reductions do not by themselves verify this geometry.

The arbitrary-dimension smaller-width part of the original square parent is
still not uniformly closed. The new all-width assertions mean every width
above the displayed start, including every ceiling carry and both width
parities; they do not mean every width m>=a.
