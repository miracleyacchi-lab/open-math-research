# Replay and scope (2026-12-15 JST)

Python 3, NumPy, integer arithmetic modulo the prime used in base.py. Run from this directory:

    python check.py
    python arithmetic.py
    python literal_adjacent.py
    sha256sum -c SHA256SUMS

`check.py` replays the six G3 literal receiver compatibility tests and five G4 normalized rank tests. An initial extended schedule regression was interrupted after these tests; it is NOT reported as a completed experiment. Its arithmetical range is separately covered by `arithmetic.py`, with sampled constructive routing (403 G3 and 300 G4). `literal_adjacent.py` checks actual finite nonzero-epsilon tangent conormal ranks on four triples. Logs record these three completed sets of checks. All finite tests are diagnostic, not a substitute for the paper proof or Lean.
