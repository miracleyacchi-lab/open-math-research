7 x m x m computational certificates (28 November 2026)

These are exact arithmetic witnesses, NOT a Lean-accepted proof of Friedland's conjecture.
The finite GF(5) base ranks and GF(3) border identities have been independently
recomputed. The integral 7x2x2 cross witness is an unverified Lean candidate.

Linux or MSYS UCRT64 (with C++ compiler):
  g++ -O3 -std=c++17 verify_gf5_fast.cpp -o verify_gf5_fast
  ./verify_gf5_fast < 7_28_factors.txt
  ./verify_gf5_fast < 7_29_factors.txt
  python verify_border_7_pure_python.py 28
  python verify_border_7_pure_python.py 29
  python cross_sector_all_dimensions.py 2 3 7 8 32

For the CROSS Lean candidate, copy TensorSevenCrossUnimodular.lean to the
formal-conjectures checkout and run lake env lean on it (no sorry).
Formal Lean acceptance is still required for all large computational certificates.
The 7x9x9 63-module Lean check should be allowed to complete separately.
