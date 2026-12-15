# Replay (Python 3, numpy for local.py)
From this directory:
  python check.py
  python check_q0.py
  python check_u0.py
  python local.py
  sha256sum -c SHA256SUMS
Finite checks: 1,295 random arithmetic samples (including 315 G24); 20 full integer routing replays (including all g=1,2,3,4 with u=0). Targeted q=0: 2,115 arithmetic cases, 18 full routing replays, including exact sigma=0 and odd demands. Targeted u=0: 35,121 arithmetic cases, 28 full replays, including both g=3 and g=4 with sigma=0. Counts are calls and may overlap; not a count of distinct formats. Six synthetic overlap normalized local matrices full rank over GF(1009); 16 coordinate two-block cell checks. No new whole original tangent matrix rank check, no Lean. These calculations are not used in place of the general allocation proof. A complete packing replay validates real star weights, counts, receiver externality, clean full-target bridges, and ordinary suffixes; local overlap checks do not certify global tangent rank on their own.
