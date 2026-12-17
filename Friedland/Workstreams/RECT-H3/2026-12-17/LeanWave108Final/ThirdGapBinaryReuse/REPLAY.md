# Exact (9,9,19) binary fixture on the third-gap route

The historic Wave7 proof is reused at just the one format needed.
`BinaryThird9919108` gives literal bounded GridSpan at the critical rank.
`ThirdNegativeReuse108` directly subtracts that verified witness from the
sign-disjoint negative callback and connects it to the backwards route.
Lean verifies that (9,9) is genuinely in ThirdNegative107 with canonical
index 2 and outside the 106-run catalog. It does **not** supply the remaining
thin and negative callbacks, nor does it prove all H3.

Use Lean 4.33.1 with Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Pin the historical sources to `53cb39adbdab13938d59043c48fdb7ce2bc1578b`
and verify `SOURCE_PINS.tsv`. In a scratch directory with the Wave7
`Finite/prefix9` scripts `fast_render.py`, `generate.py`, `search.py`
and the archived `wit-9-9-19.json`, run:

    python3 fast_render.py 9-9-19

The one restored 626,510-byte Lean data file has SHA-256
`531308cd70f1bedd0d2694a43ac5c2bb20dd19ddafb59344592a789e7461ebbf`,
exactly the original Wave7 manifest. The other sixteen widths are not
imported. No new points are searched. The data file is not duplicated here.
The Lean kernel replays its original packed inverse check, not the
untrusted generator. `ThirdGate107` and `ThirdRunGrid107` are the same
already verified dispatch and interval modules; do not rebuild their
dependencies if matching objects are available.

For genuinely missing objects, use this topological order:
`PackedGF2Fast`, `SmallModGrid`, `BinaryTangent`, `FastBinaryTangent`,
`FastGF2Data9_9_19`, `BinaryThird9919108`, `ThirdNegativeReuse108`.
Run each separately, with matching built dependencies already on LEAN_PATH:

    lean -j1 -M3350 -DwarningAsError=true -o "$m.olean" "$m.lean"
    leanchecker -v "$m"

Separate replay checks these modules against the compiled imports, not all
transitive dependencies from scratch and not the official checker.
The route uses only propext, Classical.choice and Quot.sound.
`RECEIPTS.tsv` records source/object digests, elapsed build/replay times
excluding guard wait, and peak RSS.
