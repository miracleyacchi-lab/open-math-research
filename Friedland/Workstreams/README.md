# Friedland — exact-target research index / 正式命題別索引
2026-12-09 JST. This is the current navigation and routing policy. The old [LEDGER.md](../LEDGER.md) remains a historical evidence ledger; its initial "current target" text is not authoritative for ongoing work. The exact IDs, hypotheses, and source blobs are in [targets.json](targets.json).

| Workstream | Scope | Status at this audit |
|---|---|---|
| [SQUARE-H1](SQUARE-H1/) | seven-slice square | PR #227367 open, candidate batch |
| [SQUARE-H2](SQUARE-H2/) | previous non-seven admissible square H2 | paper proof records; unconditional full Lean integration not confirmed |
| [RECT-H1](RECT-H1/) | first finite rectangle 3x4x5 | separate, not today's assignment |
| [RECT-H2](RECT-H2/) | current three-slice rectangles | active, partial proofs |
| [RECT-H3](RECT-H3/) | current first axis >=4 rectangles | active, partial proofs |
| [RECT-SHARED](RECT-SHARED/) | one canonical package shared by RECT-H2 and RECT-H3 | reusable, status per package |
| [AUX-R2](AUX-R2/) | distinct alternate reduction R2 and children | separate, H3 obstruction recorded |
| [SHARED-GEOMETRY](SHARED-GEOMETRY/) | reusable lemmas across exact targets | dependency provenance, not target closure |
| [LEGACY-REVIEW](LEGACY-REVIEW/) | unresolved routing of historical notes | not automatically assigned |

## Routing and concurrency
- Always use the FULL official ID, never a bare H2/H3 or an unqualified H2-H4. The former square target's subchild names do not identify the current rectangle targets.
- New research packages live under `Friedland/Workstreams/<route>/YYYY-MM-DD/<unique-slug>/`. Each contains TARGETS.json, PROOF.md, and compact verification material if applicable. Read targets.json and the intended route README first. Proof status, exact computation, Lean verification, official submission and merge are independent.
- Shared results have ONE canonical source. Other routes link to it rather than copying or editing it. A package must identify all affected full target IDs; dependencies cite exact paths/commits or blobs. Do not reclassify a result as accepted just because a reduction merged.
- Avoid competing appends to the 1+ MiB global ledger. New work is recorded in unique immutable per-route packages; update shared navigation only for a structural change, not every research turn. Never overwrite a concurrently created slug. Re-read main and use an expected-head nonforce atomic update; on mismatch integrate against the new head, on 429/5xx/timeout stop retrying.
- Existing dated research directories and old Lean modules stay in place, preserving all links, PRs, proofs and hashes. [2026-12-09 legacy routing map](legacy-routing-2026-12-09.json) inventories the 39 observed dated directories (10 pending exact routing). This is not an exhaustive classification of earlier archives or an independent proof audit.
- New active Lean modules should use route-specific directory/namespace (e.g. ResearchVerification/Friedland/RectH2 and ResearchVerification.Friedland.RectH2) while preserving the ResearchVerification audit namespace. Keep uncompiled drafts in their route packages. Active modules and matching root imports still require one atomic commit and strict CI; never move old active modules simply for layout.
- Check new package metadata with `python3 scripts/friedland_workstream_guard.py`, then run the existing storage guard. Neither proves mathematics nor replaces Lean/official verification.
- For research agents, the above policy takes precedence over old per-turn instructions to append to Friedland/LEDGER.md or put new notes in Friedland/Research/YYYY-MM-DD. The old fork remains submission-only.

Official definition links: [square split](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2.R1.lean), [rectangular split](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.lean), [alternate R2](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Arxiv.0805.3777.isGenericRank_of_le_critical.R2.lean). Verified PR #169348 merged (reduction, not child proofs); #227367 open/unmerged; #219231 merged four-slice result (not full square H2). Extra upstream query encountered HTTP 429 and was not retried. See [square formal integration](../Research/2026-12-09/h2-formal-integration/SUBMISSION_STATUS.md).
