# Friedland: formal submission integration

Date: 2026-12-08 JST. User-authorized preparation and submission to Left to Solve.

## Current delivery status

**The new nine-file batch is prepared but has not been submitted to Left to Solve.**
The final readback on 2026-12-08 at 15:30 JST confirmed that
[PR 169348](https://github.com/lefttosolve2/open-math-agents/pull/169348)
was restored to **open**, with its original title and body, old head
`8d17c3c15051e77a943e28d1aa026e2736fbb73d`, and exactly **one changed file**.
The new batch must not be represented as present in that PR or awaiting its
nine-file CI verdict.

The user's GitHub CLI authentication completed successfully as
`miracleyacchi-lab`. Authentication is no longer the unresolved prerequisite.
After authentication, a non-forced Git push timed out; the Git Database API,
atomic GraphQL commit operation and Contents API returned server errors,
empty responses or read timeouts. Content reads also returned HTTP 429
`haproxy queue timeout`. A further authenticated Contents request after more
than five minutes without content requests still did not change the PR head.
The transient batch-title change and temporary closure were restored, and the
original PR state was read back. No authentication secret or device code is
included in this archive. See [PUBLICATION.json](PUBLICATION.json) for the
observed actions and final state.

All **nine source files** are durably archived under `files/`. Their Git blobs
were read back and matched the prepared manifest 9/9 at research revision
`1e0906962c2d85fbbe46068d88dfc57d9579f703`. This research archive is separate
from formal submission. The prepared local merge commit is
`2798b6e7d162f7cd2a2a6a6f8cc101b94bb85b70`, with exactly nine additions
relative to official base `71976a34d7f9b77a3047a4973f67e497d3a0f2fd`:
four reductions and five finite proof candidates. Every source passes the
current official static lint. **No new candidate is claimed accepted.**

Two [re-submission patches](RESUBMIT.md) are provided: nine additions against
the checked official main, or eight additions against the original PR head,
which already contains the unchanged root reduction. Both were applied to
separate temporary repositories and the resulting nine files matched all
source byte counts, SHA-256 hashes and Git blobs. This checks patch fidelity,
not Lean proof acceptance. `PR_BODY.md` and `PR_TITLE.txt` are the reviewed,
**unposted** batch metadata.

The official local checker was attempted three times without changing its
source. Existing ancestor builds faulted before reaching the new submissions.
Two runs explicitly reported Lean exit 137; the later run faulted without a
confirmed signal in its retained log. The optional serial resource-control
prebuild was prepared but not executed. The official manual submission route
for constrained local environments is documented in the current join protocol.

The complete standalone b85 run also remains unverified: one worker with
`-M4500` reached its 1,800-second wall limit, exit 124 (1,800.34 seconds,
maximum RSS 2,573,112 KiB), before producing a completed diagnostic or final
axiom audit. Its header, two coefficient lemmas and four support lemmas passed
separate checks. Those component successes do not verify the complete file.
The exact scope of every check is recorded in [VERIFICATION.json](VERIFICATION.json)
and the source derivations in [PROVENANCE.json](PROVENANCE.json).

Separately, research CI run
[47990300988](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/47990300988)
succeeded at `89dae0179772864c9f9167bedbd474ffaa45ff0e`, including strict build,
kernel replay and axiom audit of its 263 active imports. Its verification inputs
were identical to research snapshot `40f38b505045a3c079d7f78faa47c3f61441aa0e`.
This is a historical, exact-snapshot result; it is not certification of later
concurrent changes, the full tensor geometry or the proposed submission batch.

Even if all nine prepared candidates are accepted, `s28`, `b10` and `b28`
remain open in the seven-slice reduction, and all four non-seven geometric
children remain unproved in this batch. The full Friedland conjecture and
formalization of all recorded paper results are not claimed complete.

## Archival publication approval

Automatic approval review initially blocked this eighteen-file update because
publication to the separate public research repository main branch had not
been explicitly authorized by the Left to Solve request. The user then
explicitly approved public saving of these eighteen files on 2026-12-08.
The approval covers the final records, re-submission patches and ledger append.
The already-published nine-source archive at `1e0906962c2d85fbbe46068d88dfc57d9579f703`
remains available. This archival approval is separate from the GitHub service
failures that prevented the formal submission. The payload contains no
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

The existing PR 169348 separates the seven-slice family from other first axes.
The integration preserves its original root reduction and prepares three nested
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
- [Existing submission PR 169348](https://github.com/lefttosolve2/open-math-agents/pull/169348).
- [Historical seven-slice input map](https://github.com/miracleyacchi-lab/open-math-research/blob/1025738f3b29c3ba53e7357279ec0fe02ca19f83/Friedland/Research/legacy/priority_seven/SEVEN_CLOSURE_INPUT_MAP.json).
- [Exact both-parity tail and its explicit bound](https://github.com/miracleyacchi-lab/open-math-research/blob/1025738f3b29c3ba53e7357279ec0fe02ca19f83/Friedland/Research/2026-12-08/ci-stability-and-universal-detectors/EXACT_BOTH_PARITY_TAIL.md).
