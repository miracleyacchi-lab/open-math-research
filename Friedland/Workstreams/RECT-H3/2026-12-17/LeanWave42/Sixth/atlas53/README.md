# Checked chart union for A13/A14

Lean 4.33.1 with pinned imports on LEAN_PATH:

    sha256sum -c --quiet SHA256SUMS
    lean -M4600 -j1 -DwarningAsError=true --root=. -o Early48AtlasPair.olean Early48AtlasPair.lean

RectangularH3.Middle48.AtlasPair.trusted is the composition of the
five verified chart batches (pilot and A13/A14 parts 00, 01).
The .grid theorem discharges any strict query with a matching key
at its actual expected rank. The .remainder and .original theorems
are exact residual equivalences, not unconditional closure of H3.
In particular the presence of a residual key does not imply a defect.
The previously recorded batch counts are unchanged by this composition.

The ordinary compiler accepted all five printed declarations with
only propext, Classical.choice and Quot.sound. No independent kernel
or official submission check is claimed.
