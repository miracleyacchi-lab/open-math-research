# Replay

Python 3 and numpy. Place G46 directory as h3_g46 alongside these fixed prior aliases from DEPENDENCIES.md: h3_g39=multi-donor-chunks-and-full-windows, h3_g41=subset-pools-supported-markers-and-line, h3_g43=rectangular-diagonal-pools-and-pair-splits, h3_g44=covariant-full-pencils-and-multiway-cauchy, h3_g45=two-type-matching-and-local-marker-graphs. Use fixed commits. From their parent run:

    python h3_g46/slotgraph.py
    python h3_g46/route.py
    python h3_g46/family.py
    python h3_g46/family_check.py
    python h3_g46/check.py --forward --large
    python h3_g46/check.py

The first is finite graph/degree/Hall regression. Second finite random shape/graph search comparing stated previous gates; not exhaustive. Third verifies exact integer families with unbounded-size arithmetic, fourth finite exact relaxed gate scan and two concrete actual normalized full-edge examples. Fifth is original forward marker endpoints, generates literal_forward.json and verifies full original tensor tangent rank 5984 and 540; its log check.log. It is larger than sixth and may take time. Sixth reverses ordinary pencil graph endpoints (legitimate same witness) and uses e2 marker directions; generates literal.json and verifies the small original 540 witness, with log check_e2.log. Both verify actual kernel extraction and target separation at all evaluated unmarked labels before literal verification. Optional --skip-literal-verify reproduces raw witness and normalized output only; recreate_forward.log was generated that way after first full run, with same first four output lines. SHA256SUMS identifies fixed files. Unrestricted mathematical proof of each stated family is PROOF.md, not these finite runs; no unrestricted proof or formal Lean established.
