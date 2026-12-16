Follow the bound parent packages' REPLAY.md, using the same checked imports, then invoke:
    leanchecker -v PairComplete36 PairAdded36 PairFrames36 PairBinRow36
Each per-module file in logs reproduces the relevant batch's stdout plus a PASS tag checked after exit 0. Checks timed out or interrupted are not accepted as replayed.
