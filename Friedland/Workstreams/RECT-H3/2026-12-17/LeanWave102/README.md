# Rectangular H3, Wave102: exact arithmetic dispatch and original packets

Target: third-gap `c=a+b+1` of strict rectangular H3. Source and proof
index parent: `e42296b3b4c19c66d21ee7c8d4ef70ff1fa6ec50`. Mathematical dependency:
`balanced-hessian-and-third-gap/THIRD_GAP.md` and
`exact-contact-flags-and-additive-band/NEAR_DIAGONAL.md` at paper commit
`406860f29b06ae98dba887dbedf753496ea0803d`.

## M: checked Lean results

- `third_route_complete101` classifies the exact third-gap rank into the inherited small-axis, direct-four equality, canonical nonnegative, analytic pure transport, or bounded branches. `third_route_elim_literal101` uses the original natural-number ceiling division and exposes the terminal hypotheses. It does not prove those hypotheses.
- `thirdPacketPositions102` partitions **all** original positions of a donor into contiguous packets with size between P and 2P−1; only the final packet absorbs the remainder. `thirdShiftRoute102` is a bijection of original labels, including empty other-class fibres.
- `thirdCyclicShiftPlan102` constructs the actual `PhysicalPacketPlan96` by sending each donor to the receiver three positions forward. The two forbidden receivers are exactly the donor and its immediate successor; both are excluded, including wraparound. Packet addresses, label origins, and all offsets are checked.
- `third_four_trigger_iff102` proves the exact rank-equality residue trigger. `third_four_signed_delivery102` proves local signed demand and strict nonsquare donor capacity under its explicit balanced-bit premises. `ThirdShiftCapacity102` reduces both full class sums to the unique shifted donor and proves the exact weighted slot bound for the five- and six-slot thresholds.

## O: not closed

The geometric conclusion `GridSpan` for the direct-four equality branch
is not claimed: the original balanced owner word, capacities, and
canonical pure geometric theorem still need to be composed. The finite
rectangle and canonical nonnegative branches are not discharged by this
dispatcher. No full `PaperInputs` field or planning bundle closes here:
3/13 fields and 76 planned bundles remain. There is no Left to Solve
submission or official checker acceptance.
