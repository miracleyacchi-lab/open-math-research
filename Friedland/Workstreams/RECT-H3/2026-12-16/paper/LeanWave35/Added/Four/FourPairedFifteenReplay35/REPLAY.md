Follow the bound parent packages' REPLAY.md, using the same checked imports, then invoke:
    leanchecker -v Paired4_12_18Data Paired4_12_18Plane0 Paired4_12_18Plane1 Paired4_12_18Plane2 Paired4_12_18Plane3 Paired4_13_26Data Paired4_13_26Plane0 Paired4_13_26Plane1 Paired4_13_26Plane2 Paired4_13_26Plane3 PairFinal35
Each per-module file in logs reproduces the relevant batch's stdout plus a PASS tag checked after exit 0. Checks timed out or interrupted are not accepted as replayed.
