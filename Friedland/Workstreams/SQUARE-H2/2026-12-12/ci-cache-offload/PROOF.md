# Exact-source CI offload and compiled cache handoff

The 13:10 JST desktop report identified 511 resource deferrals (263 rank, 175 shape, 73 packed). Do not submit or label them verified until a strict exact-source check succeeds. The configurable workflow accepts up to 24 named existing modules per invocation, no full-root rerun, fail-fast disabled, at most 3 concurrent jobs. This round selects the latest direct failure fixes and representative previously unoptimized rank/shape checks. Previous running checks are preserved. No repository binaries are committed. Public standard runners may have less RAM than the PC: bounded swap is an experiment, not a promise of success.

After strict --wfail build, leanchecker and public-declaration axiom checks, the workflow packages only compiled outputs from the exact local import closure, with SHA256 manifest, toolchain and dependency pins. The helper verifies the approved workflow, successful exact job, source closure, platform, logs and file hashes before importing. Existing differing PC cache products are not overwritten. The receipt explicitly distinguishes remote verification from local replay; a PC scheduler integration is still required, and Lake may recompile after import. Official endpoint audit and Left to Solve checking remain mandatory.

Usage from the managed checkout:
- `python3 scripts/square_h2_offload.py plan /path/to/latest-summary.json` produces complete bounded batches of resource-deferred modules and lists exceptions without silently dropping them.
- `gh workflow run square-h2-desktop-offload.yml --ref main -f 'checks=["EvenSeeded10_17Shape0"]'` selects exact modules.
- `python3 scripts/square_h2_offload.py import --run-id RUN --module MODULE --attempt 1 --out ../remote-receipts` imports verified artifacts only, with gh authentication and no active competing Lake writer.
  
This is a first integration candidate. It must pass the workflow and real local cache import before it can count as a practical memory fix. Do not launch hundreds of unchanged OOM jobs before representative tests.
