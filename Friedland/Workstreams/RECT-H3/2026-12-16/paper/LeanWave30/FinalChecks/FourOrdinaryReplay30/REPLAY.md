Follow FourOrdinary29/REPLAY.md, using the same checked imports, then invoke leanchecker -v in the two logged batches:
    leanchecker -v OddReduction29 OddBoth29 FlexLock29 FlexReal29 FlexCode29
    leanchecker -v FlexPulse29 FlexSeat29 FlexOrder29 FlexBounds29
Each per-module file in logs reproduces that batch's stdout plus a PASS tag checked after exit 0. Checks timed out or interrupted are not accepted as replayed.
