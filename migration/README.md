# Bounded legacy Lean recovery

The approved sources are derived from migrated ledgers, not a recursive diff against the upstream repository. The 66-file cumulative Erdos phase9 snapshot is preferred over redundant earlier snapshots. All counts and paths are expectations until checked against local Git; missing groups are explicitly reported. Two old branch refs are resolved to exact commits at execution. The other groups use fixed commit SHA values. This is not a claim that every historical result has been recovered.

The script reads local Git only, defaults to dry-run, copies regular `.lean` blobs only, caps the selection at 150 files, 12 MiB total and 2 MiB per file, rejects count mismatches and conflicts, and checks the original Git blob SHA and staged blob SHA. It does not commit, push, delete, or overwrite different content. A synthetic Git fixture passed tests of dry-run, scope isolation, CRLF/LF byte identity, exact staging, missing group reporting, idempotence, existing staged change rejection, count mismatch, overwrite rejection, file count, per-file and total-byte caps. The published script blob is `f78dd0b00881c2cf73096cb0379e7df395ff0508`. No test against the user's actual old clone has been run by this environment.

Run in the new local repository:

```bash
python migration/recover_legacy_lean.py --old ../open-math-agents
python migration/recover_legacy_lean.py --old ../open-math-agents --apply --stage
```

Review the printed manifest, missing groups, and staged diff before committing. `ARCHIVE_MIGRATION_PARTIAL` is an explicit incomplete recovery. Missing local commits may need a targeted fetch. Recovered files remain archived, not active verification modules. Porting imports and checking theorem statements and axiom dependencies is a distinct task. Historical relative ledger links still refer to the original source branch or pinned report; the migrated ledgers are kept intact.
