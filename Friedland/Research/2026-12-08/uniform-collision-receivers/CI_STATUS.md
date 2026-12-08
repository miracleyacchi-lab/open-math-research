# Lean failure repair and exact-commit verification

2026-12-08 JST. **The latest 265-module input also passed all mandatory
CI gates.** Run
[47999675517](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/47999675517),
job `147253464297`, verified exact commit
`4073a052bb6c0ebaf62ceb9c6a1ba74eaab697b0` and completed at
15:26:50 JST. Its strict build, kernel replay and audit of **1,753
declarations** all passed. The kernel replay took 688,758 ms.

The active input fingerprint is

```
15039e1abbd8d4cbda00fe3e7323d0bc90cfe7b6d92b29fc789154ebaae1a045
```

All 269 verification input files (265 modules plus the four project
inputs) are byte-identical between that checked commit and the
integration base `0bea10d4cb69d57df173605e10be11ba14f9c4a9`.
`controls/HEAD_RECONCILIATION.json` records each file's SHA-256 and
also checks the unchanged workflow and preflight scripts. The exact
successful steps and complete decoded log are preserved in
`controls/LATEST_LEAN_VERIFICATION.json`. The log has 393,815 UTF-8
bytes and SHA-256
`f295013d557ba3546105389d01f48771c62d385e6c1c0b7702906fc8713646d1`.

## Earlier exact-commit success for the arithmetic repair

2026-12-08 JST. **All mandatory CI gates passed** for commit
[`9c881cd70fe8cd8575a1c28f7db039f8b83958cd`](https://github.com/miracleyacchi-lab/open-math-research/commit/9c881cd70fe8cd8575a1c28f7db039f8b83958cd).
The completed run is
[47998344205](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/47998344205),
job `147247116187`. The run completed on 2026-12-08 at 15:12:17 JST.

| Check | Observed result |
|---|---|
| Pinned versions and complete root imports | PASS, 264 active modules |
| Strict whole-project build | PASS, `lake build --wfail` |
| Kernel environment replay | PASS, `leanchecker ResearchVerification`, 676,941 ms |
| Namespace axiom audit | PASS, 1,751 declarations, all within `propext`, `Classical.choice`, `Quot.sound` |
| Exact verified-commit report | PASS, the commit above |

The verification input fingerprint is

```
7a33426d8f7391abece6cf5572d5e981a5ab4fbb12cf03b96090a74a4ce7a8c7
```

The full decoded CI log, job steps and local checks are preserved in
`controls/LEAN_VERIFICATION.json`. The decoded log has 394,105 UTF-8
bytes and SHA-256
`7104fa18b41b5e68544e9541ee4b7254559d04af5f83c9d4f710e18aa92d1573`.

## Actual cause of the newly observed failure

The latest concurrent arithmetic module had failed in
[run 47995562669](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/47995562669),
job `147237937983`, at commit
`c5a7ce6a6519110b4982e873916732cd65a93e13`.
Its static version and import checks succeeded. The strict build failed
at `ResearchVerification/Erdos1052/TwoSourceGapArithmetic.lean`, in
`unitStepModThree`, where a sole `omega` call did not close the goal.
The log identifies a proof failure, not a download, cache or compiler
version mismatch.

The theorem says that for natural p>=3, if both p and 2p-1 are nonzero
modulo three, then p-1 is zero modulo three. The repaired proof explicitly
uses `Nat.mod_add_div` and `Nat.mod_lt`, then splits the two possible
nonzero residues. If p has residue one, p-1 is a multiple of three. If
p has residue two, 2p-1 is a multiple of three, contradicting its given
nonzero residue. The statement and every hypothesis remain unchanged.

The final source SHA-256 is
`6106e437ef7f91b031052a7c0719a3060a87cc8e8d96d3c5c395ad2fdd400907`.
All four named theorems in that file passed local source compilation with
warnings as errors and a strict target Lake build. The complete project
then passed the CI gates listed above. The namespace audit counts all
audited declarations, including generated supporting declarations; its
observed count is 1,751, not an extrapolation from the number of named
theorems.

## Stabilization measures retained

The previously merged version-pin/import preflight, atomic source/import
publication rule, and main-branch concurrency policy remain in force.
Lean is `4.33.1`, FormalConjectures is pinned to
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib to
`0df444a360eaa60ab8c11dca51a86af692955474`.
No warning, kernel, or axiom gate was disabled to obtain success.

This continuation's mathematical bundle adds no active Lean module.
The subsequent concurrent FullRelationJetBudget module has its own
successful 265-module check recorded above. Before this bundle's
publication, the active verification fingerprint is compared with
that latest successful commit. A later change to active verification
inputs requires its own exact-commit result; an unchanged paper-only
publication does not need a redundant full build.

## Scope

This is research-repository verification, not official acceptance of
the assigned conjecture. The new nu1 geometry, donor/receiver arguments,
five-slice partial tangents and their complete geometric interfaces are
paper proofs with the explicit exact controls and reviews. They are not
certified by the Lean success reported here. Existing algebraic Lean
modules retain their own narrower stated scopes.

The separately archived nine official submission candidates are outside
the active root and are not certified by either research CI run. The
concurrent archive reports official checker faults during ancestor
builds. Its delivery and acceptance status is preserved; see
`CONCURRENT_RESEARCH_RECONCILIATION.md` for the distinction.
