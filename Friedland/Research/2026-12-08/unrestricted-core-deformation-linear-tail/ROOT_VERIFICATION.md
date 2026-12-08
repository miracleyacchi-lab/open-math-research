# Verification record and limits

2026-12-08 JST. The prior `continuation/` bundle was treated as immutable.
The current work began by reading the main-branch ledger at the exact commit
and blob in `START.json`, and by verifying the preceding source bundle.

## Written arguments reviewed independently

The root openness proof was reviewed by all three research workstreams.
The zero-plane edge case was explicitly repaired by including d=0 in the
finite list of relative Grassmannians. All final reviews point to the
corrected hash. The final theorem uses fixed numbers of homogeneous columns,
not a rank observed only at the special tuple.

The full gamma geometry and high-overflow formulas were read in full by the
root and independently by the mixed-map workstream. The one-overflow extension
was read by the root and the arithmetic workstream. The root read both exact
tail proofs and the original width-one border proof. The bounded-grid bridge
was checked directly against the assigned Lean statement by the mixed-map
workstream. Hash locks and exact reviewed copies are preserved.

## Executed exact controls

The geometry workstream checked the actual polynomial-remainder recurrence
over Q[t]/(t^a+t-1) for s=4,...,40, and all ten required small one-overflow
minors at a=15,23. The geometry scripts were then run from an isolated
standalone copy with no old continuation directory; their outputs were
byte-identical. The exploratory 80-case script is retained as exploration,
not reclassified as part of the final infinite theorem.

The root separately constructed twenty original radial/mixed systems at
a=49,51,53,55. Both nonzero core-tail corrections are retained and no
predicted Schur matrix is supplied. All positive systems have homogeneous
rank a and augmented rank a+gamma. Two genuinely deficient old power
assignments are retained as expected negative controls. The geometry
workstream independently reviewed this implementation and its rational lifts.

The arithmetic workstream executed the old-input and final-corollary integer
scripts. The final run covers 989 dimensions, 125714 surplus profiles,
502856 critical/carry samples, and 20769 border samples. The written proof
establishes the universal range; the tests check signs, endpoints, residue
classes and ceilings.

The mixed-map workstream reran fourteen targeted projective-chart cases
across two primes, polynomial-pencil positive and negative controls, and
one literal dependent-column mixed fixture. Those controls do not prove
generic mixed transversality in all widths and do not add new small-format
coverage to the main theorem.

## Packaging and publication checks

`verify_bundle.py` checks every published file against the package manifest,
all historical source copies against their Git-blob and SHA256 identities,
the exact reviewed copies/targets, and verbatim inclusion of every integrated
proof component. This verifies artifact integrity; it is not a Lean kernel
verification of the mathematics. The final Git update preserves concurrent
repository contents and appends the research ledger rather than replacing it.

## Remaining limits

The original assigned square parent is still open outside the stated new
tails and previously established project ranges. In particular no uniform
proof of all a<=m below the new starts is supplied. The small-width mixed
relative-position criterion is a remaining nonvanishing problem. No geometric
Lean compilation, official submission, or change to existing automations
was made in this continuation. No literature-priority claim is made.
