# Stable matching tails: independent dimension-only coverage

Base 061c3483ce3c8a62fb0d5ce2713580d251ffb826. Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Direct input source hashes are in INPUT_SHA256. No dependency on the other Wave 20 packages.

For positive gap u with u+2<a and 4≤a≤e, assume a=2t+d, de=t(a+u−2), and d(a−u−2)≤4.
Then every b≥e of the same parity as e has a genuine GridSpan witness at the official expected rank for (a,b,b+u).
The balance equation makes R(e)=t(e+u) exact and supplies a matching at e. The positive critical slope falls by increments of four when the offset decreases, so the bound ≤4 forces all later offsets to be identical. Use G59's genuine width-two tangent lift at every step and the existing bounded-grid bridge.

The four checked corollaries are (a,u,e)=(11,5,70),(11,6,75),(11,7,80),(12,8,45). They need no seed at any earlier width. These are width tails, not additional removed keys from a full seed list. No claim of completing the H3 theorem or the official checker.

Check SHA256SUMS, then, with compiled prior imports on LEAN_PATH:

    lake env lean -M3100 -j1 -DwarningAsError=true -o StableMatchingTails.olean StableMatchingTails.lean

Seven #print axioms receipts are in the log. The build is a Lean elaboration and kernel check, not an independent verifier.
