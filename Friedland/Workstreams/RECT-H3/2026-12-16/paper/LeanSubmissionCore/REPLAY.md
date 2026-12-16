# Replay on the pinned repository and toolchain

Run from this directory on GitHub. Lean is 4.33.1, Mathlib is
`0df444a360eaa60ab8c11dca51a86af692955474`. The sibling Lean directories
are from the previous archive at `d62b7e633e0a00411128869ef3f187d54649d231`.
The default entry is `SubmissionCurrent`. Explicit audit/frontier requests
use the same resolver but are not in the default dependency graph.

```sh
sha256sum -c SHA256SUMS
python3 replay.py --plan
python3 replay.py --check-data
python3 replay.py --entry QuotientCase413 --mathlib /path/to/mathlib
python3 replay.py --mathlib /path/to/mathlib
# Optional compatibility audit; not part of the submission-shaped entry.
python3 replay.py --entry ScopeAudit --mathlib /path/to/mathlib
```

`--plan` does not run Lean or generate certificates. `--check-data` hashes
only selected generated sources and checks their import headers. The
untrusted generators cannot stand in for checking their Lean outputs.
By default a Lean replay is clean, uses one worker and -M3072, and treats
warnings and unexpected axioms as failures. Use --lock PATH only to
serialize with other Lean jobs. Large dependency closures should be run
outside a single short interactive window.
