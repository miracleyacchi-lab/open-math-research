# Replay

Use Lean 4.33.1, Mathlib at 0df444a360eaa60ab8c11dca51a86af692955474 with matching oleans, and Python 3 on Linux.

```sh
sha256sum -c SHA256SUMS
python3 verify.py /path/to/mathlib
python3 count_plateaux.py
```

The verifier reconstructs the packed certificate source literals in a temporary directory, verifies every file digest before Lean starts, resolves local dependencies, and checks modules sequentially. No Python Boolean is accepted as a proof. A single source and its prerequisites may be rebuilt with `--only MODULE`. Optional `--lock /path/to/lock` serializes Lean execution across independent replay processes too. The repository stores point data and hashes rather than committing 1.6 MB of reconstructed right-inverse literals.

To inspect the reconstructed standalone certificate files without running Lean:

```sh
python3 materialize_binary.py /path/to/empty-directory
(cd /path/to/empty-directory && sha256sum -c /absolute/path/to/RECONSTRUCTED-SHA256SUMS)
```

`STAGE.log` is the core rebuild; `ADDITIONS.log`, `CONTACT-FLAG.log`, `PACKET-SLOTS.log`, `PACKET-CONDITION.log`, `DIAGONAL.log`, `REFINED.log`, the nodal logs, and `SmallAtlas/full.log` record the separately replayed supplements. `GENERATOR-VERIFY.log` checks the integrated generation path and a generated certificate. Wall time measured in a locking replay may include queue time.
