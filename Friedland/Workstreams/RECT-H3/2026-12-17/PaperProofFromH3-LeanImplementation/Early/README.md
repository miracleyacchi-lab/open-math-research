# Early diagonal: the two actual odd-by-odd exceptions

The fixed BOUNDARY manuscript lists exactly two exceptions to its odd-by-odd geometric construction: (5,5,8) and (7,7,12). The two checked binaries here give *literal full-tangent witnesses* at ranks 13 and 25. The original replay used prime 1009; this reuse-friendly check uses GF(2) independently. The bounded-grid proof treats the dimensions and positions literally, not through a dimension count or generic rank assertion.

generate.py encodes each original three-arm matrix over GF(2), constructs a right inverse by column elimination, and checks every output against the literal original columns. The pinned six-array factor/response data are reduced to balanced binary lookup trees. Lean FastBinary rechecks the packed identity by definitional reduction and the already verified FastBinaryTangent soundness converts the modular matrix identity to GridSpan at the indicated critical rank. It does not trust the Python search or internal elimination. No new proof of odd-by-odd general geometry is claimed.

EarlyOddDiagonal136.lean discharges these two independently of the abstract diagonal inputs. With the existing even diagonal theorem, the only diagonal callback remaining is the actual odd-by-odd nonexceptional geometry. The other initial gaps are untouched.

Run ./run.sh OddData5_5_8 OddData7_7_12 EarlyOddDiagonal136. The published source and proof logs are covered by SHA256SUMS. Verified in strict Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 under the shared memory guard. These are independent per-module checks, not the official release check.

| Module | Strict Lean | Independent replay |
|---|---|---|
| OddData5_5_8 | 1.735 s / 567,860 KiB | 10.348 s / 567,684 KiB |
| OddData7_7_12 | 6.889 s / 831,856 KiB | 11.840 s / 810,004 KiB |
| EarlyOddDiagonal136 | 3.771 s / 3,212,040 KiB | 12.259 s / 2,835,500 KiB |
