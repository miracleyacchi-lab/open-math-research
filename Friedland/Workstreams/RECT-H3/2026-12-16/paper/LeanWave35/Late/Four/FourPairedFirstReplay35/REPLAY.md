Follow the bound parent packages' REPLAY.md, using the same checked imports, then invoke:
    leanchecker -v Paired4_10_20Data Paired4_10_20Plane0 Paired4_10_20Plane1 Paired4_10_20Plane2 Paired4_10_20Plane3 PairClass34 PairFirst34
Each per-module file in logs reproduces the relevant batch's stdout plus a PASS tag checked after exit 0. Checks timed out or interrupted are not accepted as replayed.
