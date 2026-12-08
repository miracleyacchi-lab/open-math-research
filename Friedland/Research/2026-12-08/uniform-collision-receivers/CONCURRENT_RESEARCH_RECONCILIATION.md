# Reconciliation with concurrent research

2026-12-08 JST. Before publication, the research main branch advanced
from the successful repair commit
`9c881cd70fe8cd8575a1c28f7db039f8b83958cd` to
`0bea10d4cb69d57df173605e10be11ba14f9c4a9`. These changes were fetched
and fast-forwarded, preserving this continuation's uncommitted bundle.
The latest Friedland ledger has a new entry after the previous
`d4ab4c56451d69e99f598da9876a1b1f3c5022fe` ledger blob. Publication
appends to that latest ledger; it does not replace it with the older one.

## Full relation jets

The concurrently published
`../full-relation-jet-valuation/PROOF.md` was read, together with its
ledger entry and `ResearchVerification/Friedland/FullRelationJetBudget.lean`.
Its normalized relation construction uses the whole constant left
kernel, including relations caused by saturation, rather than only
duplicate cross rows. It proves isolated-cluster results under explicit
hypotheses, a finite valuation algorithm for a fixed affine pencil, and
a sharp support-cut valuation for one actual 5-by-6-by-6 arc. It does
not assert simultaneous global independence in all square formats.

The current donor construction uses disjoint repeated pairs in saturated
two-dimensional donors. Its two explicitly displayed cross relations
per pair suffice for the particular donor/receiver configuration proved
here. It does not claim that these cross relations exhaust the left
kernel of an arbitrary saturated cluster. The new multi-receiver result
and the concurrent whole-relation normalization address different
steps; neither implies the unresolved global noncancellation theorem.
No change to the frozen donor proof is required by this concurrent work.

The new concurrent paper is recorded as context, not a new unreviewed
dependency of this bundle's mathematical theorems. Its condensed
published proof and its stated finite computations are distinguished
from an independent reproof or rerun of every one of its certificates.

## Active verification and archived submission sources

Commit `4073a052bb6c0ebaf62ceb9c6a1ba74eaab697b0` adds the module
`ResearchVerification.Friedland.FullRelationJetBudget` and its root
import atomically. Its two named theorems concern whole-relation span
membership and a specific integer dual certificate. The module does
not formalize the global geometry. The active input now contains 265
modules and has static fingerprint

```
15039e1abbd8d4cbda00fe3e7323d0bc90cfe7b6d92b29fc789154ebaae1a045
```

The successful 264-module run at `9c881cd` is retained as evidence for
the repaired arithmetic proof, but it does not verify the added module.
The subsequent 265-module run `47999675517` passed at exact commit
`4073a052bb6c0ebaf62ceb9c6a1ba74eaab697b0`, including strict build,
kernel replay and audit of 1,753 declarations. Its 269 input files match
the integration base byte for byte. The full log and source comparison
are recorded separately in `CI_STATUS.md` and the accompanying controls.

The concurrent `Friedland/Submissions/2026-12-08/formal-submit/` archive
contains nine proposed official submission files and a delivery report.
They are outside the active `ResearchVerification` root. The report says
that the new batch was prepared but not sent, and that official checker
attempts stopped during ancestor builds, including two recorded exit-137
failures. Research CI success does not certify those nine files, their
official checker, or their acceptance. This continuation preserves that
archive without changing its delivery or acceptance status.

The concurrently added Erdős reports are also retained unchanged. They
do not enter the new Friedland mathematical dependencies.
