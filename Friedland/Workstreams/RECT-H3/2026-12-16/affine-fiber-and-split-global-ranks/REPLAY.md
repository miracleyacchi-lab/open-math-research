# Replay

Run in this directory:

    sha256sum -c SHA256SUMS
    node width_four_replay.js | diff -u width_four_replay.log -
    node width_parking_replay.js | diff -u width_parking_replay.log -
    node split_replay.js | diff -u split_replay.log -

The width-four run checks the explicitly bounded arithmetic remainder in WIDTH_FOUR_MANY.md; it is not a brute force general proof. The split run is exact GF(1009); it includes one raw full-tangent instance and ten normalized examples, not a proof of unrestricted graph feasibility. For the noncomputational statements, check the active generic-rank opens and source-specific vertical fibers in the proofs. The independent stationary audit checked the compatible conic gluings, virtual pivots and actual row deletions, source-free cycle valuation, and exact small-a budget inequalities. The large-a aspect proof uses the separate rational cubic lemma and not the finite replays. No Lean execution or official acceptance is implied.
