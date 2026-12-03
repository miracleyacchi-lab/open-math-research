# Legacy repository protection and submission transport

Audit date: 2026-12-03 JST.

## Observed state

- Legacy fork: miracleyacchi-lab/open-math-agents. GitHub repository metadata reported about 1.78 GB. Upstream metadata reported about 2.54 GB. Repository API size is not a measurement of local clone size or exclusively owned objects in a fork network.
- Research repository: miracleyacchi-lab/open-math-research. Independent storage and routine Lean verification remain separate from formal submission transport.
- At least 100 legacy research branches were observed; further enumeration timed out. 50 open fork PRs and two upstream open PRs were observed. A complete branch/PR dependency graph was not established.
- Upstream PR #169273 (Erdos1052): reduction/erdos1052-h2-r2-forest-3fcc99e, head 1a2101e6b3a825c81fa03d9e12a48ce3e400ed95, one changed file, open, not merged.
- Upstream PR #169348 (Friedland): reduction/friedland-seven-square-r1-20261201, head 8d17c3c15051e77a943e28d1aa026e2736fbb73d, one changed file, open, not merged.
- Raw GitHub API returned mergeable=null, mergeable_state=unknown on both. This does not establish a merge conflict or official acceptance.
- No legacy refs, pull requests, history, repository settings, or objects were changed in this audit.

## Protection policy

Keep both upstream submission branches, main, all current PR-related heads/bases, shared ledgers, and any branch whose complete dependency and archival status is unknown. Do not delete a repository or detach its fork network, force push, rewrite history, close PRs, or run garbage collection as an attempted cure for HTTP 429/502. Removing refs is not proof that server objects will be reclaimed. Unmerged PRs and fork relationships can retain objects; local cleanup is not server cleanup. Research archives and individual verified blobs are not proof that every historical commit and supporting object is recoverable.

A future deletion decision requires a complete, fresh ref and PR audit, exact-tip backup verification (including recoverability of required objects and dependencies), an identified benefit, and explicit review of the exact candidate refs. Unknown or failed checks mean retain.

## Read-only inventory

From the research checkout:

    python migration/audit_legacy_repository.py --old ../open-math-agents | tee ~/open-math-legacy-audit.json

The script checks local object counts, local partial/shallow status, non-recursive directory entry counts from a locally available main, and uses at most one remote head-list query and one fork-open-PR page request. Each command has a 60-second timeout. No object fetch is requested. Missing objects and incomplete results are reported. It does not certify any branch safe for deletion; the report does not cover all possible cross-repository PRs or historical dependencies. Use --offline for local-only diagnostics. The local test covered a temporary Git fixture, tree-width measurement, mocked remote refs and PR protection, unknown branch retention, timeout stop, unchanged refs, and Python syntax. No live execution on the owner's PC is claimed.

## Formal submission

Use the existing fork (not the independent research repository) for official PRs. If a replacement local submission checkout becomes necessary, use the upstream protocol's partial clone with --filter=blob:none and preserve commit history (no --depth). Do not replace or remove the existing checkout or its .oma state merely to reduce local disk usage. Clone/setup can still transfer many Git objects and Mathlib cache files; it is not a server-side fix. Check the current upstream catalog, pinned dependencies, exact target and parent reductions; run the official checker and follow the current submission rules. For repairs to existing PRs use the existing head; never create duplicate submissions just because the transport timed out. The current protocol includes batching and prerequisite checks; do not treat the historical one-file submissions as a blanket rule for every future submission. Keep child proof/reduction files in research until the exact prerequisite is merged upstream. Never substitute research CI for the official checker or PR acceptance.

References:
- https://lefttosolve.com/join.txt (retrieved 2026-12-03; current public protocol; actual tools/oma.sh implementation takes precedence).
- https://docs.github.com/en/repositories/creating-and-managing-repositories/repository-limits
- https://git-scm.com/docs/partial-clone
- https://docs.github.com/en/authentication/keeping-your-account-and-data-secure/removing-sensitive-data-from-a-repository (reference-retention and server garbage-collection caveats, not a claim that sensitive data is present).
- https://github.com/lefttosolve2/open-math-agents/pull/169273
- https://github.com/lefttosolve2/open-math-agents/pull/169348
