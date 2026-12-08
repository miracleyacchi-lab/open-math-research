# Lean environment: verified merge and subsequent main changes

2026-12-08 JST. This record preserves independently retrieved GitHub
metadata, original job logs, and the executed local static checks.
The full machine-readable evidence, including the decoded job log, is
[MAIN_MERGE_VERIFICATION.json](MAIN_MERGE_VERIFICATION.json).

## 1. The merged Lean environment passed all three strict gates

The completed
[main merge run 47989506823](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/47989506823)
and its
[verification job 147218051400](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/47989506823/job/147218051400)
both report **success** for the exact commit

    6c5a91cbc90d993148b9e76510fb50fcc4479fd7

The run was created at 2026-12-08 13:49:39 JST and its completed status
was updated at 14:07:09 JST. The original log explicitly reports this
verified commit, rather than only the branch name.

| Gate | Observed result |
|---|---|
| Preflight regression checks | Six tests passed |
| Pinned versions and active root coverage | Passed; 262 active imported modules |
| Build with warnings treated as errors | Passed with build argument --wfail |
| Kernel environment recheck | Bundled leanchecker completed successfully on ResearchVerification |
| Axiom audit | 1,736 declarations under ResearchVerification; all within the allowlist |
| Allowed axioms | propext, Classical.choice, Quot.sound |

The kernel recheck action reports 879,138 milliseconds, approximately
14 minutes 39 seconds. Its explicit success record is preserved; a quiet
interval while the checker runs is not treated as a failed run.

The run's exact verification-input fingerprint is

    312c27e7d55eb0958f41fa7dc5566e9c00a822b4d7b264f288b0ed6beb9567e6

This value is present in the original CI preflight output and matches
the local check at the same commit. The pinned versions are:

| Component | Pin |
|---|---|
| Lean | leanprover/lean4:v4.33.1 |
| FormalConjectures | 9097e2f90e66d2f6244209cb1c07f7120d17ec53 |
| Mathlib | 0df444a360eaa60ab8c11dca51a86af692955474 |

The stored log contains 389,251 UTF-8 bytes. Its SHA-256 is
591a07e9b62a6473a1aed0717d2773f219374ed63e142d835479323e5b586185.
The JSON also retains the stable API/log URLs and exact timestamped
excerpts for the preflight, build, leanchecker, axiom audit, and final
commit report. It does not depend on a temporary log-download redirect.

## 2. Local checks were repeated at the verified baseline

At local HEAD 6c5a91cbc90d993148b9e76510fb50fcc4479fd7, both commands
completed with exit code zero:

    python scripts/lean_preflight.py --json
    python -m unittest -v scripts.test_lean_preflight

The first returned the same 262-module inventory, dependency pins, and
verification-input fingerprint as CI, with no missing imports added.
The second passed all six regression cases: commented imports, pin
drift before synchronization, duplicated/deleted modules, fingerprint
changes after proof edits, missing newly added imports, and mismatched
dependency revisions.

These local checks are static checks and regression tests. The full
Lean build was not repeated for this audit; the independently retrieved
completed CI run supplies the build, kernel, and axiom-audit evidence.
The active Lean sources, root imports, and workflow were not edited by
this recording step.

## 3. Subsequent main changes are recorded separately

At 2026-12-08 14:20:48 JST, the current remote main head was

    bee8349fe4b3866e8f0d0310abadb1a4771b01dc

The most recent relevant Lean run was
[47990300988](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/47990300988),
for commit

    89dae0179772864c9f9167bedbd474ffaa45ff0e

with
[job 147225315422](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/47990300988/job/147225315422).
**This later run and job have now completed successfully.** The run's
completed status was updated at 14:25:29 JST, and the metadata and
finished job log were independently retrieved and checked by 14:28:40
JST. This supersedes the earlier in-progress observations, which remain
in the JSON's history.

| Later-run gate | Observed result |
|---|---|
| Preflight and regressions | 263 active modules; all six tests passed |
| Build with --wfail | Success |
| Kernel environment recheck | Success; 954,807 milliseconds |
| Axiom audit | 1,739 declarations; all within propext, Classical.choice, Quot.sound |
| Verified commit printed in log | 89dae0179772864c9f9167bedbd474ffaa45ff0e |

The later run's fingerprint, read directly from its preflight log, is

    4617f59d846eb3e2208ba242410d309985a81dd0701aa694da41fa994b1cad65

The new CollisionDifference module appears explicitly in its build and
axiom output. The decoded latest job log has 392,171 UTF-8 bytes and
SHA-256
c3ec39c7614ded79b8934cf05847cddcde1b575232ab8d345ad07da0268a852f.
Its full text is not duplicated in the evidence file: the stable source
URL, checksum, and necessary timestamped excerpts are saved instead.
The earlier baseline log remains stored in full.

The GitHub comparison from that run's commit to the current remote
head contains six research/documentation-only file changes. None
changes the Lean modules, root, pins, preflight scripts, or workflow.
The successful later run therefore covers the same verification inputs
as that observed main head. Its success is established by its own job
log and metadata, independently of the earlier merge run. The exact CI
commit remains 89dae017..., while the input-equivalent documentation
head is bee8349...; these two commit identities are kept distinct.

## 4. The scope of the Lean result

The baseline 262 modules and 1,736 declarations, and the later 263
modules and 1,739 declarations, are repository-wide counts under
ResearchVerification, including multiple research projects. They are
not counts of newly proved Friedland theorems.

The integrated SparseRootNorm algebraic module is included in the
successful log, with its five norm/evaluation/root-count theorems using
only the allowed axioms. This does not formalize all the geometry that
uses those lemmas.

In particular the new beyond-common-reserve arguments for actual mixed
tuples, first-stripe classification, eight-/ten-/eleven-slice receivers,
global shared-factor assembly, and the resulting geometric tail are
paper proofs with separately stated exact algebraic controls. They
have **not** been converted into an end-to-end Lean proof of the
original Friedland statement. CI success applies to the active imported
Lean environment at the recorded inputs. It is not official acceptance
of the research, nor an upgrade of every research document to a
kernel-checked theorem.
