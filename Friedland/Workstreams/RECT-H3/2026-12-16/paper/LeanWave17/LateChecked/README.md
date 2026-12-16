# Wave 17 late verified increments

- The complete cached proof of (9,16,20) passed. `Wave17NineFinal.short9_through_17` now gives every strict short case for first axis 9 through width 17. The reduced nine-row seed list has twelve remaining entries.
- `Packet.Split.grid_keys` proves literal grid spanning over 81 further explicitly selected middle lower keys. This raises the separate named-route census to 26,139/26,430 (291 outside). See `Middle/Split/replay`; each key is accounted for by an actual split-recipient construction, not a numerical rank assertion.
- `AxisGraph.Split.strict_one` constructs the previously conditional overlap witness on the exact divisible first-remainder and label-budget gate stated in `Core/SplitOne/AxisSplitOne.lean`. No new axioms or general H3 claim.
- The independent (13,13,30) terminal check did not pass: slice 4 exceeded the bounded kernel-memory allowance. It is not counted.
