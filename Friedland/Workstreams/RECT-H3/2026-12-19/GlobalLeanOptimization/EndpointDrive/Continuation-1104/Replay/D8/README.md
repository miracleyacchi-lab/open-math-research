# D8 physical BAND input, (13,38,375;437)

Use `replay-numeric.sh <quick.cpp> <new-directory>` (C++17-compatible
g++, Python 3 and NumPy). The allowed source is the SHA-256-pinned
`Continuation-1031/Replay/D8FiniteAudit/quick.cpp`. The plain numerical
trace is 17,273,957 bytes and is regenerated, not checked in. The smaller
structural record is concatenated from `d8-structure-and-pivots.json.part*`
and pinned by the replay script. It stores row and column selections,
free coordinates, exact matrix hashes and every carry size; it is not a
Lean certificate receipt. All 438 use prefix pivot columns. D8's rank 11
terminal window has only 11 pivot rows of the 49 actual equations; its
free dimension is zero. No dense 3000-square matrix is constructed.

The Lean connection uses the actual seed 1, lag 0, the original ordered
standard front marks and weighted window marks over ZMod 1009.
`BandD8Physical1104` reads the weights and physical arms.
`BandD8WindowMatrix1104` uses those same marks and the single actual
pair-kernel table to form the 49 rows in archive order. The carry
induction in `BandCarryAllIntroduced1104` retains previously introduced
slices even after they leave the support of the next physical test.
It does not assert the individual saved kernels agree with the actual
physical matrices. The missing inputs are the actual pair kernel,
375 actual slice kernel checks, and 62 actual window kernel checks.
Common normalized free-tail identities can be reused for all checks;
full inverses on the entire stress space are unnecessary.
