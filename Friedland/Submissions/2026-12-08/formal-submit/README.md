# Friedland: formal submission integration

Date: 2026-12-08 JST. User-authorized preparation and submission to Left to Solve.

## Current delivery status

**The root reduction is formally merged. The remaining eight files are pushed
to the fork, but their new upstream PR could not be created.**

At the 2026-12-08 16:21:49 JST readback:

| Item | Observed state |
| --- | --- |
| Root reduction, [PR #169348](https://github.com/lefttosolve2/open-math-agents/pull/169348) | Merged at 16:11:06 JST; merge commit `b9b49a39aca29b69856b326d8e727f00147a13fb` |
| Eight additional files | Native Git push succeeded; GitHub ref API independently returned head `41b24dc4943529ca5e2c8ae64f506d6135659b61` |
| New eight-file official PR | No matching PR found after REST, GraphQL and standard CLI creation errors |
| Official acceptance of the eight new files | Not obtained; no claim of an active official batch submission |

The [pushed source snapshot](https://github.com/miracleyacchi-lab/open-math-agents/tree/41b24dc4943529ca5e2c8ae64f506d6135659b61) contains **three reductions and five
finite proof candidates**, all byte-identical to the nine-source archive. Its
branch is `submission/friedland-eight-candidates-20261208`, with inspected main `8c2a11f467625c7267d4ab67026ed790e646b085` as its sole parent. Exactly
eight paths are added. The unchanged root reduction was already on that main
snapshot and is excluded from the new diff. The three inherited ancestors and
six checker/catalog/rule files were unchanged at that snapshot.

Authentication as `miracleyacchi-lab` is complete. The native, non-forced push
succeeded in 33.251 seconds. PR creation then returned an empty REST response,
an integration-permission error through the connector, and GitHub server errors
through authenticated GraphQL and `gh pr create`. The browser comparison page
also returned HTTP 500 after one reload. The final exact-head PR lookup was
empty while the fork ref still matched `41b24dc4943529ca5e2c8ae64f506d6135659b61`. See
[PUBLICATION.json](PUBLICATION.json) for the observations and history.

[PR_BODY.md](PR_BODY.md) and [PR_TITLE.txt](PR_TITLE.txt) are the **unposted
eight-file PR draft**. [RESUBMIT.md](RESUBMIT.md) gives the continuation procedure
using the existing pushed branch. Check for a late-created PR before another
create request. The two preserved patches reproduce earlier preparations;
they are not instructions to resend the already-merged root or overwrite the
current branch.

All **nine original source files** remain archived under `files/`, with the
previously verified 9/9 matching Git blobs at research revision
`1e0906962c2d85fbbe46068d88dfc57d9579f703`. The historical nine-addition local
commit `2798b6e7d162f7cd2a2a6a6f8cc101b94bb85b70` was not the transmitted head.
The current remote eight-file head is recorded separately in
[BATCH_MANIFEST.json](BATCH_MANIFEST.json). Source archival and fork delivery do
not themselves create an upstream PR or establish Lean acceptance.

Every prepared source passes the official static lint. Three new full local
checker attempts faulted while building an unchanged ancestor before reaching
the new candidates; two explicitly reported Lean exit 137, while the third's
signal was not confirmed. The optional serial ancestor prebuild was prepared
but not run. The documented manual submission route is the intended route for
the eight-file batch.

The full standalone b85 source remains unverified after a 1,800.34-second
timeout (exit 124; peak RSS 2,573,112 KiB). Later diagnostics established a
narrower result: its exact numeric prefix passed with synchronous elaboration
in 354.980 seconds, and a separate prefix grouping the same certificates into
three aggregate proofs passed under default elaboration in 350.336 seconds.
The latter diagnostic uses permitted proof constructs and does not alter the
frozen submission source. Neither diagnostic includes the complete final
`Border 7 85 2 289 7` assembly. Details, source hashes and scope boundaries are
in [VERIFICATION.json](VERIFICATION.json) and [PROVENANCE.json](PROVENANCE.json).

The separate historical research CI run
[47990300988](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/47990300988)
succeeded at `89dae0179772864c9f9167bedbd474ffaa45ff0e` for its 263 active imports.
That exact-snapshot result does not certify later concurrent work or this new
eight-file batch.

If all eight new candidates are eventually accepted, the seven-slice inputs
`s28`, `b10` and `b28` will still be open. All four non-seven geometric children
also remain unproved in this batch. Neither the full conjecture nor the Lean
formalization of every paper result is claimed complete.

## Archival publication approval

Automatic approval review initially blocked this eighteen-file update because
publication to the separate public research repository main branch had not
been explicitly authorized by the Left to Solve request. The user then
explicitly approved public saving of these eighteen files on 2026-12-08.
The approval covers the final records, re-submission patches and ledger append.
The already-published nine-source archive at `1e0906962c2d85fbbe46068d88dfc57d9579f703`
remains available. This archival approval is separate from the GitHub service
failures that prevented creation of the new eight-file PR. The payload contains no
credential material or device code.

## Exact target

`Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2`.

For every admissible ordered square format `(a,m,m)`, put
`r = ceilDiv (a*m*m) (a+m+m-2)` and `D = 2*(a*m*m)+1`.
The target chooses fixed factor arrays `x,y,z` in `Fin D` **before** the
universal quantifier over complex tensors. For each tensor it then supplies
complex variations in all three tangent arms. The ordering, critical-range,
three-slice odd-width exception, exclusions `a != 5,6`, and the separately
isolated `(7,8)` case are preserved.

The exact parent source is the `H2` declaration in
`reductions/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.lean`
of the official repository. The three imported ancestor files at the checked
upstream snapshot are byte-for-byte equal to the preserved 2026-12-01 sources.

## What the initial audit found

The research baseline was `1025738f3b29c3ba53e7357279ec0fe02ca19f83`.
Its active Friedland directory had 138 Lean files and 497 explicit theorem or
lemma declarations. These numbers exclude generated declarations and do not
count independent solutions. They consisted of arithmetic, polynomial,
linear-algebra and conditional constructions. The active sources did not yet
connect the broad even-axis or odd-tail paper theorems to the actual tensor
predicate.

The baseline also omitted `ResearchVerification.Friedland.CollisionDifference`
from the root import list. Preflight detected the missing import. A successful
earlier CI run does not certify that later incomplete tree. Publication must
reconcile the latest main branch and preserve concurrent fixes.

The previous subjective percentage assessment is not a measure of Lean
formalization or of the work remaining for the open parent. No such percentage
is used here.

## Formalization obligations

| Result recorded in the research archive | Starting formal status |
| --- | --- |
| All even first dimensions, every ordered square width | Paper geometry and exact finite certificates; no complete tensor-level Lean proof |
| Seven-slice family, every width | Conditional Lean closure from seven seeds and five boundaries; exact finite proof integration incomplete |
| Nine-slice family, every width | Paper closure and actual-factor certificates; no complete Lean closure |
| Eleven- and thirteen-slice families, every width | Paper closure and actual-factor certificates; no complete Lean closure |
| Odd-axis large-width tail | Paper geometric proof; selected polynomial/arithmetic components formalized |
| Remaining odd axes and smaller widths | Mathematically open in this research; no proof is asserted |

The seven-slice closure uses seeds
`(m,r)=(7,19),(8,22),(9,25),(10,28),(15,45),(28,90),(85,289)`
and width-two boundaries at `(m,r)=(9,25),(10,28),(15,45),(28,90),(85,289)`.
The historical input map identified `s28`, `b10`, `b28`, and `b85` as lacking
complete integrated kernel acceptance. Historical records and fresh executions
are kept separate.

The four row-certificate leaves for the separate seven-by-nine branch were
already merged on 2026-11-29: PRs 53827, 53549, 53400 and 53183, by @kaceymon.
Their parent PR 36794 is also merged. This is existing work and is not submitted
again as a new result.

## Intended submission structure

The merged PR 169348 separates the seven-slice family from other first axes.
The eight-file branch uses that existing root reduction and adds three nested
reductions:

1. Seven slices: a finite collection of exact seeds and boundary predicates,
   with a proved Cross certificate, exact ceiling arithmetic and the existing
   all-width growth theorem providing the implication to the full family.
2. Other axes: explicit even-axis, small-odd-axis and large-width-odd hypotheses,
   together with the remaining odd region. The sufficient tail threshold is
   `ceilDiv (45*a*a + 1271*a + 49100) 50`, exactly the documented bound
   `ceil(9*a^2/10 + 1271*a/50 + 982)`.
3. The four-square seed packet: separate exact children for s7, s8, s9 and s10,
   with one candidate proof for each child.

These are **reductions**, not proofs of their hypotheses. A parent closes only
after all of its children are proved. Any complete finite proof is listed
separately in the final submission manifest and must pass the actual official
checker before local acceptance is claimed.

## Validation and provenance

Lean is pinned to `leanprover/lean4:v4.33.1`, Formal Conjectures to
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib to
`0df444a360eaa60ab8c11dca51a86af692955474`.

The official checker and linter are used without weakening their restrictions.
The allowed axioms are `propext`, `Classical.choice`, and `Quot.sound`.
There are no placeholders, added axioms, `native_decide`, or changes to the
official target. An isolated check against a copied target is recorded as an
isolated check, not as the complete official checker.

Submission sources, byte hashes, verdicts, commands, public PR state, and the
remaining obligations are recorded alongside this document as work completes.
Only explicitly successful executions count as verification. A pending,
cancelled, timed-out or faulted execution is not a success.

## Primary sources

- [Official submission protocol](https://lefttosolve.com/join.txt).
- [Official verification requirements](https://github.com/lefttosolve2/open-math-agents/blob/d4e8d084b334b96dd9fd84a9066f32632ff8140b/VERIFY.md).
- [Exact assigned parent](https://github.com/lefttosolve2/open-math-agents/blob/d4e8d084b334b96dd9fd84a9066f32632ff8140b/reductions/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.lean).
- [Merged root-reduction PR 169348](https://github.com/lefttosolve2/open-math-agents/pull/169348).
- [Historical seven-slice input map](https://github.com/miracleyacchi-lab/open-math-research/blob/1025738f3b29c3ba53e7357279ec0fe02ca19f83/Friedland/Research/legacy/priority_seven/SEVEN_CLOSURE_INPUT_MAP.json).
- [Exact both-parity tail and its explicit bound](https://github.com/miracleyacchi-lab/open-math-research/blob/1025738f3b29c3ba53e7357279ec0fe02ca19f83/Friedland/Research/2026-12-08/ci-stability-and-universal-detectors/EXACT_BOTH_PARITY_TAIL.md).
