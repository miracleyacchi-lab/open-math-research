# Path resolution for the unchanged boundary proof and its dependencies

2026-12-08. Every path in the **Bundle path** column is relative to the
root of this distributed bundle (the directory containing the integrated
`PROOF.md` and `README.md`). These mappings resolve legacy path strings
without changing the reviewed proof bodies or their hashes.

The main boundary proof remains SHA256
`bd3e5bc61cb1ec9699fc7f07a565bc5a79661fe4d4f2ba4e64c676f6bc499d2c`.
The eight unchanged boundary source copies are pinned in
`boundary/SOURCE_PROVENANCE.json` and
`boundary/ADDITIONAL_SOURCE_PROVENANCE.json`. Every copied body was
verified against its recorded Git blob; the additional four sources
were reread for the purpose specified below. Root-owned source origins
are in `root/SOURCE_PROVENANCE.json`.

## 1. Direct dependencies of the new nu1 boundary theorem

| Reference written in the frozen proof | Bundle path | Used result |
|---|---|---|
| `sources/EXTENDED_CORE_BORDER_AND_SCHUR.md` | [boundary/sources/EXTENDED_CORE_BORDER_AND_SCHUR.md](sources/EXTENDED_CORE_BORDER_AND_SCHUR.md) | Original radial and mixed equations, homogeneous strip elimination, and original cross-head reconstruction. |
| `interpolation/RADIAL_OVERFLOW_AND_FORK_NORMALIZATION.md` | [boundary/sources/RADIAL_OVERFLOW_AND_FORK_NORMALIZATION.md](sources/RADIAL_OVERFLOW_AND_FORK_NORMALIZATION.md) | Sections 1–3: exact first two overflow columns, including both common symmetric-polynomial corrections. |
| `core/EFFICIENT_STAR_AND_FULL_NU3_DETECTORS.md` | [boundary/sources/EFFICIENT_STAR_AND_FULL_NU3_DETECTORS.md](sources/EFFICIENT_STAR_AND_FULL_NU3_DETECTORS.md) | Sections 2–3: ordinary five-slice/two-mark and three-slice/one-mark detectors; Section 6: common fixed-support parameter space. The new nu1 theorem does not invoke this source's nu3 lift. |
| `sources/PREVIOUS_BOREL_AND_FERRERS_PROOF.md` in the new Borel corollary | [boundary/sources/PREVIOUS_BOREL_AND_FERRERS_PROOF.md](sources/PREVIOUS_BOREL_AND_FERRERS_PROOF.md) | Section 1: fixed-point reduction; adapted to codomain dimension gamma>=rho in the new corollary. |
| `BOREL_WITH_EXTRA_RESIDUAL_ROWS.md` | [boundary/BOREL_WITH_EXTRA_RESIDUAL_ROWS.md](BOREL_WITH_EXTRA_RESIDUAL_ROWS.md) | Safe rank at least min(rho,dim S), hence conormal upper bound `[K-rho*q]_+`; not an exact gamma-row statement. |

The `interpolation/` and `core/` prefixes in the frozen boundary proof
describe the layout of the **previous** coefficient-one bundle. Their
unchanged bodies are now stored under `boundary/sources/`, as shown above.

## 2. Transitive scalar inputs actually used by the new nu1 proof

| Legacy reference inside an unchanged source | Bundle path | Used scope |
|---|---|---|
| `../sources/UNIFORM_INTERPOLATION_IDENTITY.md` in the overflow source | [boundary/sources/UNIFORM_INTERPOLATION_IDENTITY.md](sources/UNIFORM_INTERPOLATION_IDENTITY.md) | Sections 1–2 give the low-degree annihilator recurrence. The source's separate six-plane example has s>=6; that example is not invoked at s=4 or 5. The recurrence and the smaller-degree instances are explicitly rederived in the scaled-copy Section 5 and the actual-overflow source. |
| `../sources/PREVIOUS_SCALED_COPY_PROOF.md` in the efficient-detector source | [boundary/sources/PREVIOUS_SCALED_COPY_PROOF.md](sources/PREVIOUS_SCALED_COPY_PROOF.md) | Sections 2–3 and 5: the nu1 scalar gadget, actual scaling of all four rows, and the coefficient `c(b,L)` with its true degree condition. Its older a>=3tau global construction is not substituted for the newer efficient ordinary groups. |

These two sources were added to make the scalar dependency chain locally
readable. Their full historical ranges are not silently imported into the
new theorem; the new proof keeps its own hypotheses and degree checks.

## 3. Global width arithmetic, the inherited border, and the a=9 alternate proof

| Reference written in `root/NEAR_QUADRATIC_BOUNDARY_AND_BANDS.md` or its source | Bundle path | Used scope |
|---|---|---|
| `../boundary/ALL_ODD_BOUNDARY_DETECTORS.md` | [boundary/ALL_ODD_BOUNDARY_DETECTORS.md](ALL_ODD_BOUNDARY_DETECTORS.md) | The new all-odd rho-plane detector theorem. |
| `sources/PREVIOUS_PROOF.md`, equation (18) | [sources/PREVIOUS_PROOF.md](../sources/PREVIOUS_PROOF.md) | The inherited one-width border used in global Section 5. From the root arithmetic file itself, the correct relative path is **`../sources/PREVIOUS_PROOF.md`**. |
| Previous `core/EFFICIENT_STAR_AND_FULL_NU3_DETECTORS.md`, nu3 section | [boundary/sources/EFFICIENT_STAR_AND_FULL_NU3_DETECTORS.md](sources/EFFICIENT_STAR_AND_FULL_NU3_DETECTORS.md) | Only the a=9,m>=217 old-tail component of the consistency corollary, not a dependency of the new nu1 boundary theorem. |
| `../sources/FIVE_SLICE_SCALAR_GADGET.md` inside that nu3 section | [boundary/sources/FIVE_SLICE_SCALAR_GADGET.md](sources/FIVE_SLICE_SCALAR_GADGET.md) | The explicit 16-by-15 rational gadget, all four row families and the all-s>=4 scalar nonvanishing proof. Auxiliary for the previous nu3 construction only. |
| `../sources/EXACT_PAIR_RECTANGULAR.md` inside the expected-core discussion | [boundary/sources/EXACT_PAIR_RECTANGULAR.md](sources/EXACT_PAIR_RECTANGULAR.md) | Exact pair-core theorem supporting that previous expected-core tail. The new star-line boundary core is computed directly as `a+2*rho*k` and does not need this pair theorem. |
| `../sources/RESTRICTED_CORE_WITH_DEPENDENT_FIRST_FACTORS.md` | [sources/RESTRICTED_CORE_WITH_DEPENDENT_FIRST_FACTORS.md](../sources/RESTRICTED_CORE_WITH_DEPENDENT_FIRST_FACTORS.md) | Previous exact core-sector and expected-core statements. Its bundle-root location is `sources/`, not `boundary/sources/`. |
| `../sources/PRIOR_ALL_WIDTHS_A9.md` | [sources/PRIOR_ALL_WIDTHS_A9.md](../sources/PRIOR_ALL_WIDTHS_A9.md) | Historical stronger result, all m>=9 at a=9; the newly presented m>=82 consequence is an alternate proof. |
| `PRIOR_ALL_WIDTHS_A11.md` / `PRIOR_ALL_WIDTHS_A13.md` | [sources/PRIOR_ALL_WIDTHS_A11.md](../sources/PRIOR_ALL_WIDTHS_A11.md), [sources/PRIOR_ALL_WIDTHS_A13.md](../sources/PRIOR_ALL_WIDTHS_A13.md) | Historical all-width coverage retained; the new boundary instances do not count as additional solved formats. |

The fixed assigned statement is available at
[sources/ASSIGNED_PARENT_CONTEXT.lean](../sources/ASSIGNED_PARENT_CONTEXT.lean).
The original full tangent/minor and quantifier arguments are kept separate
from the derived radial coordinate formulas.

## 4. Verification artifacts cited by the new proof

These are relative to `boundary/` in the frozen boundary proof and all
exist in that directory:

| Artifact | Bundle path |
|---|---|
| Finite-base verifier | [boundary/verify_all_odd_small_bases.py](verify_all_odd_small_bases.py) |
| Its 398 exact certificates | [boundary/ALL_ODD_SMALL_BASE_CERTIFICATES.json](ALL_ODD_SMALL_BASE_CERTIFICATES.json) |
| Original radial/mixed checker | [boundary/verify_literal_boundary.py](verify_literal_boundary.py) |
| Its twelve exact systems | [boundary/LITERAL_BOUNDARY_CHECKS.json](LITERAL_BOUNDARY_CHECKS.json) |
| Superseded exploratory root-unity check | [boundary/verify_cyclic_boundary.py](verify_cyclic_boundary.py) |
| Global arithmetic verifier, relative to `root/` | [root/check_boundary_arithmetic.py](../root/check_boundary_arithmetic.py) |

The exploratory root-unity route is explicitly not a proof dependency.
Historical checker filenames mentioned inside older unchanged sources
describe the predecessors' execution records; they are not new executable
requirements and are not represented as rerun here. The current proof's
mathematical inputs and its own current verification artifacts are all
locally readable through the tables above.

## 5. Source identity check

The eight boundary copies come from the fixed repository commit
`cb275af8a8bc692a29bf5c27ad74dc0edabb6903`, with source directory

`Friedland/Research/2026-12-08/efficient-shared-marks-coefficient-one-tail/`.

Their full original paths, Git blobs, byte counts and SHA256 values are
recorded in the two provenance JSON files. In particular, the two moved
source bodies have not been rewritten to adjust links. This path table
provides the missing layout context while preserving the proof and review
hashes.
