# Actual checks
Executed from local package with Python 3.13 and NumPy 2.3.5, exact modular int64 arithmetic. No rank-dependent retry. Run:
  python arithmetic.py
  python family_check.py
  OPENBLAS_NUM_THREADS=1 python -u check_balanced.py 14,20 24,35 83,119 105,145 153,220 163,194
  OPENBLAS_NUM_THREADS=1 python -u check_balanced.py 153,220 163,194 208,285
The first rank run stops at (105,145), GF1019, at invertibility of E_L; independent same-input diagnosis gave rank 181 of 182. This failed sample is retained, not reseeded. The second command completed the other six checks. A streaming execution was unavailable and an earlier attempted call was rejected before execution. The completed ranks are 13/14 literal reduced checks, 259 projected basis checks (small full basis / larger fixed 3), 2 full conic jets, 2 original tangent matrices. The numerical left realization uses the fixed dense chart with rho=1; the analytic proof establishes nonempty opens, not invertibility of every chart. Arithmetic scan uses retained prior scripts specified by --prior and --twoend (defaults are their canonical sibling paths), 44,252 formats. No Lean or official verification. Code and log Git blobs from the executed directory:
gate.py 86f19abdc92c1560062988ea7c88a46257163d35
arithmetic.py e203cbd570458cf74d57139038cea78691670bc2
check_balanced.py bf9c7e5b6a9e89f2e7051c4c3a8e1d1ef2febdd6
arithmetic.log 27735b4e90f9c16eff356a7ebc20fb33802ecf1d
checks.log 7dc8b8b1fdca7ee8e310d2146c3e4a2cd83601b6
checks_resume.log 88135e4fc0d0694eb13ee0c236a76c82963ccb72
family_check.py 6d8689c9750c8239ad5ec8336baf16cd362a9ae9
family.log 17fc5a365ef9f9b864c6439ef04ad54e292bd489
