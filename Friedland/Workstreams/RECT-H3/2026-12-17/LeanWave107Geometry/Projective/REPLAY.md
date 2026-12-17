# Nonlinear replay
Use the preceding differential packet (its six modules are labeled preceding-differential), Lean 4.33.1, the same Mathlib as the project and the prior dependency
sources identified in DEPENDENCIES.tsv, in that order. The second hash is
SHA256 of the UTF-8 concatenation of the source SHA256 and the recursively
computed *project* dependency hashes in import order (ContactOpen uses
its source hash directly). The table does not hash Mathlib or the Lean
installation. No verified dependency source has been edited.

From a directory with the new modules and BUILD_ORDER, put this directory
and the compiled prior dependency directories first in the matching
LEAN_PATH. Reuse matching prior objects. For each new module:
```sh
set -eu
while read -r m; do
  lean -j1 -M3350 -DwarningAsError=true -o "$m.olean" "$m.lean"
  leanchecker -v "$m"
done < BUILD_ORDER
```
VERIFY.tsv records the passing invocations only, measured with elapsed
monotonic time and wait4 child ru_maxrss on Linux. Figures exclude
waiting for the shared lock, prior-object recovery, and failed
development attempts. Only one heavy process at a time was run with a
4,450,000 KiB MemAvailable guard. The included .log and .kernel.log are
the actual axiom and replay outputs. Lean's leanchecker replays from
imports; this is not an independent kernel implementation or the official
Left to Solve checker. SHA256SUMS excludes itself.
