# Unsubmitted alternate split of the live H3.R1.H2 child

Candidate only, **not a proof of the four hypotheses**. The file in
reductions/ is a proposed *replacement* for the earlier research draft with
the same R1 slot, not a simultaneous second use of that slot. No upstream write.
Use an available reduction number and re-run all checks before any filing.
Upstream snapshot: `0258d94ebd387297fa7f686ce01c0d6be4f87ac6`.

The parent is unchanged. Instead of requiring every integer-grid witness in
each child, ask only for complex tangent witnesses at the ends of constant
critical-rank runs. A decreasing finite budget finds such an endpoint in the
same active region of the official child. The projection of the last factor
is at unchanged rank; only afterwards is the original ancestor's
`CriticalReduction.bounded_of_witness` applied with the smaller bound.
In particular no oversized grid point is silently reused and no target
tensor is fixed before the factors. In H1 a removed successor stops the run;
this matters, for example, when projecting from (6,6,10) to (6,6,9).
All four carve-outs are automatic for a≥13.

Endpoint owners:
* H1: 4≤a≤12, retaining the official exclusions.
* H2: a≥13 and (c≤L+4 or E≤3b).
* H3: 13≤a≤47, c≥L+5 and E>3b.
* H4: a≥48, c≥L+5 and E>3b.

The branches refer to the endpoint dimensions, not those of the projected
point. The four statements require neither the inclusive upper boundary nor
a proof of a generic-rank lower bound. No geometric assumption is hidden in
the reduction. Its size does not estimate the size of its child proofs.

**Verified locally:** upstream static lint of the actual file (lint.json)
and strict Lean plus separate kernel replay of the unchanged proof body
against the literal parent and an imported, already proved copy of the
ancestor grid lemma (not an added axiom). The two extraction sources are
SHA-checked in extract.py. `python3 extract.py UPSTREAM > CapReplay107.lean`
reproduces that local test file; see INPUT_SHA256. Use the original GridBase
from the paper and Lean 4.33.1 as in the backwards core. The non-header
candidate body is taken byte-for-byte. The original upstream module graph
was not rebuilt. **Not verified:** official ancestor compilation, check.sh,
transitive audit by the official runner, four branch proofs, acceptance.
