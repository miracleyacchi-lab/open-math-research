Wave5: every strict 5×9×c format, 10≤c≤31 (22 cases), Lean kernel
passes under -j1 -M3072, using 11 rank-plateau endpoints. In addition
a literal GridSpan witness for 4×9×13 is checked through a smaller
pair-space quotient. Its certificate Lean source shrinks 61220 to
18463 bytes; in the same case the original vs quotient verification
was 4.484s/674716 KiB versus 4.828s/701140 KiB on this run, so the
quotient is not claimed to improve RAM or time in this benchmark.

Run python3 materialize.py; sha256sum -c SHA256SUMS; compile modules.txt
in order under pinned Lean 4.33.1 and the existing pinned Mathlib.
All mathematical checks reduce in Lean with rfl; Python is not trusted.
Prior modules: Plateau, BinaryTangent, FastBinaryTangent, PackedGF2,
PackedGF2Fast, NodalPlateau, ShortEven, ShortPlanes and transitive deps.
FastRows is not imported by these new proof files; its exact prior
path/hash is supplied for reproducible existing width-eight prerequisites.
