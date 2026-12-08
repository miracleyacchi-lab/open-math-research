# Reproducing the full-residual geometry workstream

Run commands from the extracted artifact root: the directory containing
`geometry/`, `root/`, `bands/`, and `mixed/`. The artifact does not require
a sibling copy of the earlier `continuation/` bundle. Use Python 3 and NumPy;
the optional exploratory script also imports SymPy through its pinned helper.

```bash
python geometry/verify_higher_overflow.py
python geometry/verify_one_overflow_bases.py
python root/verify_full_gamma_literal.py
```

The first command verifies the actual functional by exact arithmetic in
\(\mathbb Q[t]/(t^a+t-1)\), using the independent remainder recurrence of
\(Q_a(X)/(X-t)\). It checks \(s=4,\ldots,40\): 9,879 below-overflow,
777 first-overflow, 9,879 higher-overflow, and 703 star products. The output
is `HIGHER_OVERFLOW_CHECKS.json`.

The second command verifies ten exact finite-base minors for the
\(\gamma=s-2\) one-overflow case at \(a=15,23\), covering every coefficient
in a superset of all Ferrers assignments. The output is
`ONE_OVERFLOW_BASE_CERTIFICATES.json`; the script and proof explain the
characteristic-zero rational lift.

The third command is the root workstream's independent implementation of
the original radial and mixed equations, including both core-tail terms.
It checks 20 positive systems and two intentionally failing old assignments.
Its output is `../root/FULL_GAMMA_LITERAL_CHECKS.json`. The reviewed snapshot
and findings are pinned in `INDEPENDENT_ROOT_REVIEW.md`.

The optional earlier diagnostic is:

```bash
python geometry/explore_star_residual.py
```

It compares several random-tail and naive-monomial stripe families in finite
dimensions. Its recorded rank losses are exploratory failures of those
particular assignments, not counterexamples to the corrected full detector
theorem. This diagnostic is not a dependency of either proof.

## Bundled source resolution and packaging check

The three geometry scripts prefer their exact dependencies in `sources/`:

- `RADIAL_OVERFLOW_AND_FORK_NORMALIZATION.md`, the unchanged pinned scalar
  source used by the two main checks;
- `verify_all_odd_small_bases.py`, the unchanged finite-minor helper;
- `PREVIOUS_LITERAL_EQUATIONS.py`, the unchanged literal-equation helper
  imported by the optional exploration.

The helpers have no additional local-file imports. Their external imports
are standard-library modules, NumPy, and, for the literal helper, SymPy.
The scripts retain an original-workspace fallback solely for compatibility;
the bundled paths are sufficient. The other three directly cited pinned
proof sources are also copied unchanged into `sources/`.

Only dependency-path resolution changed in the three geometry scripts during
packaging. All three mathematical proof texts and the independent-review
snapshot hashes are unchanged. References to `continuation/...` inside the
frozen texts identify the historical source locations; `SOURCE_PROVENANCE.json`
maps each such directly cited source to its unchanged bundled copy.

`STANDALONE_PACKAGING_CHECKS.json` records execution of the two main checks
in an isolated temporary artifact root without the earlier bundle, plus an
import-only check of the exploratory script. Both regenerated certificate
files are byte-for-byte equal to the previously verified files. The eighty
exploratory configurations were not repeated because their mathematical code
did not change.

## Mathematical deliverables

- `HIGHER_OVERFLOW_FORMULA.md` proves the actual scalar responses for every
  degree in the inherited tail lists.
- `FULL_GAMMA_STAR_CORE.md` proves the maximal positive residual detector for
  every odd \(a\ge49\), explicitly includes star faces, and gives its
  unrestricted mixed deformation and expected-core consequence.
- `ONE_OVERFLOW_AND_LOWER_SURPLUSES.md` closes the intermediate one-overflow
  remainder and derives every positive allowed lower surplus at odd
  \(a\ge49\).
- `SOURCE_PROVENANCE.json` records the fixed original source blobs and the
  proof/check artifact hashes.

The infinite ranges are proved symbolically by the moment identity,
coefficient-gap independence, Borel classification, projective incidence
and properness. The finite checks verify formulas, the two finite bases,
and literal implementation details. They are not extrapolated to infer
generic rank in untested dimensions. The original Friedland parent is
covered only after the separate parent arithmetic and reconstruction
conditions have been applied to the displayed detector parameters.
