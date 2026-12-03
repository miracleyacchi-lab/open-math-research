# Legacy fork audit — 2026-12-03 JST

User's read-only local audit (no remote changes):
- Local clone is shallow. Origin promisor/filter settings absent.
- 566315 packed objects, 3 packs, 1495090 KiB packed storage, 9 local refs.
- Local main snapshot 2c51b93c40315f0d44015065a3363a1ce9b3503f: root 27 entries, reductions 1831, proofs 4079, statements 2847, tools 21, data 9. diagnostics unavailable at that snapshot (exit 128).
- Full remote heads enumeration timed out. The subsequent fork PR inventory was not reached; it is not an empty inventory.
- No ref is certified safe to delete.

GitHub's recommended single-directory width is 3000 entries, so the observed proofs directory exceeds that recommendation even without any research branches. This is a plausible load factor, not a demonstrated cause of the 429/502 errors. Local pack size and remote repository size are different measurements.

Decision: retain the existing local clone and fork, preserve both submitted reductions and historical research branches. Do not unshallow the existing clone in place, repack/prune as a remote remedy, force-push, or delete refs on an incomplete audit. Continue ordinary research in open-math-research. When needed, prepare a separate full-history partial clone (blob:none, main only initially, no tags, no checkout initially); add the upstream remote, verify the clone is nonshallow and promisor configuration is present, and fetch required branches explicitly. This is a local transport optimization, not a guarantee that the remote errors disappear. No new clone or official setup was executed in this audit.

The current public protocol explicitly recommends blob:none rather than depth-limited history, and permits manual submission through the GitHub CLI when the normal local client cannot be used. Official target/prerequisite, checker, axiom and submission rules still apply. No duplicate or premature submission. The local user should check pending rejections before new official work; the public endpoint was not accessible through this chat's web fetch. Do not interpret that as no rejections.

References:
- https://lefttosolve.com/join.txt
- https://docs.github.com/en/repositories/creating-and-managing-repositories/repository-limits
- https://git-scm.com/docs/partial-clone
