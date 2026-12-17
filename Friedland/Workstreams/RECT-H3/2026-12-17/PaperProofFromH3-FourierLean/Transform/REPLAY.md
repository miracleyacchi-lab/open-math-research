# Guarded replay

Pinned paper and earlier Lean source snapshots: SOURCES.tsv. The older
table-map and primitive-root proofs are used as interface references; the
present files import only the indicated Mathlib files and preceding
files of this packet.

Lean 4.33.1 with mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474.

~~~sh
bash run.sh StationaryFourierTransform129 StationaryFourierReduction129 StationaryFourierPhysical129
sha256sum -c SHA256SUMS
~~~

The runner takes the common flock, tests MemAvailable >= 4450000 KiB,
uses Lean -j1 -M3350 with warnings as errors, and applies a 210-second
timeout separately to Lean and to the independent leanchecker. Each
module has raw logs and exact per-command time/peak-RSS stats.
