# Reproduce diagnostics
Run from this directory (Python 3 + NumPy):
    python dp_check.py
    python arithmetic.py
    python check.py
    sha256sum -c SHA256SUMS

DP tests: 3,841 bounded patterns/ranks vs previous lower bounds, 2,724 strict improvements; 21 independent exhaustive GF(2) point counts. Arithmetic range 4<=a<100, a<=b<220, exact feasible c intervals, 29,830 nondivisible ternary cases, 8,507 new odd rounded cases; 994 ternary and 864 odd concrete schedules sampled. Actual GF(1009): five restricted-cross rank tests passed (two full actual finite-epsilon conormal ranks checked). First run seed 1902 on (13,36,40,t=6) failed the pure-owner scalar dimension genericity gate before the cross-rank check; retained in literal_initial.log. Changed seed to 1903, which independently passed, see literal_retry.log. Updated check.py now uses 1903, and gives diagnostic actual/expected dimensions on any future initial rank mismatch. The initial run's four successful tests and retry's one successful test constitute the five passes. This is finite diagnostic evidence, not a proof of the general theorem or a Lean verification. The replay script has not been rerun as one combined command after the retry; constituent tests have completed.

The previous version of base.py and prior_rank.py are carried unchanged for reproducing arithmetic in the same prime. Prior SHA256 manifest checked in its own directory; an initial invocation from the new directory was corrected and all prior hashes matched.
