# Anchor gap certificate: replacing width enumeration with endpoint arithmetic

Scope: SQUARE-H2 only. Source pin 83b6dbc534e33f7f97c6198d86b00a8f7f3e54b3. Exact current anchor-list statements unchanged.
Existing result: expected_step_le, expected a (m+2) <= expected a m+a, from SquareWidthAnchors.

If l and u have the same parity and r(u)=r(l)+a(u-l)/2, then all intervening step increments equal a: otherwise, adding the upper bounds of every increment gives a strict inequality at u. Therefore no interior or terminal width of that interval is an anchor. Partition each parity by existing anchor starts; for consecutive starts l,n, use u=n-2, and for the last use the last admissible width of that parity. Each check uses only an exact integer ceiling at two endpoints. This replaces the original finite forall over widths, with no change to the geometric construction or theorem.

Independent exact JS verification: 13 lists; 52354 total Fin-domain elements previously covered by exhaustive decidability; 516 parity intervals now; all original anchor lists matched independently by direct enumeration, and every endpoint equality passed. The ratio 52354/516 concerns width-domain size versus interval count, not measured runtime or full-H2 cost. Arithmetic used exact integers within JS safe range.
The Lean candidate is AnchorGapCertificate.lean, isolated from active root until strict compile, kernel replay, and axiom audit. No Lean/lake in this chat environment. It does not solve any still-open geometric input, and it is not an official submission. To integrate after successful targeted validation: replace the 13 existing anchor_list proof bodies by exact AnchorGapCertificate.anchor_list_<a>, import that module in both integration files, and register root atomically. Preserve old files and the latest torus-cross simplification. No full PC sweep, no weakening of official checks, no additional axioms.

Sources:
- ResearchVerification/Friedland/SquareH2/OddFiniteIntegration.lean (blob b90b993e64a0e78ab2ea4ed2d735140904a74d46)
- ResearchVerification/Friedland/SquareH2/EvenAnchorIntegration.lean (blob 30c8fee1ecb3409bda53c2ffce807fed0ca6d9b5)
