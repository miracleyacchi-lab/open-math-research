# Square H2 recovery: 2026-12-16 22:01 JST

Scope: preserve all accepted proof sources; no official submission and no new Lean kernel acceptance in this step.

## Exact archive replay audit
- Run 49785586432, artifact 16994115641, ZIP SHA256 1a30510a8e6ee02ee1aa64d882242918ddb06bfca924d9fc7e742c34848c0bac.
- All 151 pinned ZIPs (150 candidates + source preflight, 1,238,906,298 bytes) obtained with exact digest.
- 11,085/15,599 distinct modules matched source and dependency object hashes; no mismatches among these matches.
- 4,514 missing from the V9 full source closure. 3,936 are unique modules not present in the five partial receipts; two are original integration endpoints (SquareAssembly and ReviewSquare). Remaining 576 correspond to nine accepted baseline grouped cases that V9 unnecessarily split.
- Baseline artifact 16837508013 (SHA256 85ecad18df94dbef23848cd107b41887612725aca3cd3d2ae975260f3a2df0ea) reports those nine original groups kernel-accepted. All nine match the original hashes recorded in the V9 split metadata exactly.
- The V10 adapter preserves nine original grouped hashes, without rewriting proof declarations, and leaves all other refinements/pins unchanged. Exact projection: remove 567 obsolete split modules, replace nine unmatched group roots with original hashes, 15,032 modules total. Projected replay complete 11,094; projected missing 3,938 (five unfinished case modules + two endpoint modules), conditional on full preflight and dependency audit.
- Local targeted audit: verified SHA256 and receipt source/object/log/kernel files of 5 of 6 needed archives; 9/9 old root integrity passes; 115/123 distinct direct dependency hashes exactly match chosen objects from prior audit. Remaining 8 come from 529,216,766-byte artifact 16793267975 (Bundle8_33, FinIntervals, PanelSplit, PanelWalk, ScatterOtherBlocks10/11/13/14); local connector did not return it. This is explicitly not an acceptance of the updated full closure.
- V10 source adapter commit 7c31a2c8a517fbb62efb6c030bdbc52f3ca6d081; source preflight workflow commit 965c52c4828cd5a4e0e8d08049fe3791ddf274aa (must match all 8,608 checked source pins, exact V9 projection, and endpoint blobs; no --check).
- Targeted six-archive dependency audit script commit fed2c14a176c8ce49c48c6b56f6f291a0c2b991a; workflow commit a58193ca068ad56bfe802e40baec43d752e197a5. The workflow is configured to run on these pushes; run IDs not yet confirmed because commit-run connector argument binding fails. No change to in-progress proof jobs.

## Each remaining case: live GitHub jobs verified in-progress in proof stage
The counts are last uploaded receipt, NOT current live completion.
| case | prior checked/reused | closure | remaining | run |
|---|---:|---:|---:|---:|
|22_25|1337|1664|327|49784830295|
|22_26|1399|1794|395|49784821638|
|23_23|1498|2481|983|49784832533|
|23_24|959|2213|1254|49784836546|
|23_26|1147|2124|977|49784824422|

56/61 individual cases have accepted receipts. Final exact dependency closure and two endpoints still need checking. No changes to verified Lean sources. No claim of official acceptance or submission readiness.
