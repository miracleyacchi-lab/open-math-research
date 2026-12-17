# Exactly three historical Wing witnesses used at the third gap

`wing_joint_grid108` constructs literal bounded GridSpan witnesses at
the exact critical ranks of (19,22,42), (20,20,41), and (24,24,49).
Only the old ordinary AOP proof DAG nodes needed by those three roots are
included. No split, donor mask, or rank certificate was searched anew.
The array of 1,473 constructor nodes and its three root instructions is
validated by Lean, not Python. This does not recheck the entire historical
Wing range or solve the full negative or positive thin callbacks.

Use the SHA-pinned Wing41 source archive from base revision
`53cb39adbdab13938d59043c48fdb7ce2bc1578b`. Restore the three
`Early29Reg19/20/24.lean` source inputs listed in the existing
Wing41 `SOURCE_INDEX.tsv`; no builds of those full modules are needed.
The exact reachable-node extraction is reproduced by:

    python3 replay_selected_wing.py PATH_TO_ARCHIVED_SOURCES | cmp - WingThirdRoots1081.lean

Use Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474,
and the pinned `PacketLowerAtlas`, `SplitBatch27`, `PlateauEndpoint`,
`SplitGridBatch27` plus their matching imports. Build only the inputs
missing cached objects and the two new modules, separately:

    lean -j1 -M3350 -DwarningAsError=true -o "$m.olean" "$m.lean"
    leanchecker -v "$m"

The separate replay is against already built imports, not a new clean
build of all ancestors or an official checker pass. Only standard axioms
are used. Measured build time, replay time, peak memory and hashes are in
`RECEIPTS.tsv`. The official full H3 goal remains open.
