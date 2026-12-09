# Verification record
Python 3.13.5, NumPy 2.3.5, Numba 0.65.1. Run:
  OPENBLAS_NUM_THREADS=1 python -u check.py
  OPENBLAS_NUM_THREADS=1 python -u check.py curve
  OPENBLAS_NUM_THREADS=1 python -u -c "from check import curve; curve(5,12,13,1009); curve(5,12,13,1013)"
The last command's equivalent inline invocation timed out at 200 seconds, after the GF1009 result. No completed result for GF1013 is asserted. First two commands completed normally. All published logs are exact completed output.
Executed local Git blob hashes:
check.py c0a57735b3051896ff905aa0d878332ebb68b587
h2.log 594fe183e26ac171a5e9dcca7548ffda9d2ea233
curve.log 1d9780ecd5af966c4adc5890f4672ce8ce5920c5
positive.log 739747ee81825c11a1102d8635f8fc4652978b05
The H2 theorem is analytic; 18/18 modular checks and 1501 exact integer controls are supporting checks only. Curve formula/actual tangent checks: 14/14 ordinary cases, plus one completed positive-corank case. No full H2/H3 proof, no Lean or official verification. Repository guard equivalent API metadata/byte-size checks only; full local repository unavailable.
