# Square H2 recovery: 2026-12-16 22:40–22:44 JST

## New kernel-accepted individual cases
- (22,25): run 49784830295 success, artifact 17001689549 SHA256 7224e774494fe46d37217c8e629321c5e59a2d464e1d94c19bd1bb6a1362b2f7. 327 new and 1337 reused = 1664/1664; no failed/blocked modules; exact root SeedGroup4, axiom audit one declaration. Max recorded RSS 8.729 GiB.
- (22,26): run 49784821638 success, artifact 17003086839 SHA256 5ff196e0f3e149f023f6b62d11e543595a93a20e04ecdeb407eba9dc5e88abf9. 395 new and 1399 reused = 1794/1794; no failed/blocked modules; exact root SeedGroup13, axiom audit one declaration. Max recorded RSS 8.981 GiB.
- Local exact source, object, log, kernel, resource and dependency audits passed against the V10 preflight. All 722 new sources were previously missing and match the final closure. Prior 8608 pins retained; 9330 total frontier pins. Delta commit b34627263c375b9f8334895091ed0a715657c1a3.
- Individual accepted case count: 58/61. Neither case receipt claims the official endpoint accepted.

## V10 source and reuse audit completed
- Source preflight run 49802055622 success, artifact 17002191079 digest 36d71a34313d3d8b994bbb860dfdaf56abe060456501278f602b82ceda3e81cc. Exact V9 projection: 15032 modules, all 8608 prior frontier pins, unchanged SquareAssembly and ReviewSquare blobs, nine original groups retained, 567 unneeded split modules removed.
- Preserved group audit run 49802454203 success, artifact 17001536169 SHA256 7a8c2146a66fc7ea46faa58d1a5429c31436430672b9fcff79bdd3151bfc0a2f. Nine original accepted roots and all 123 distinct direct dependency object hashes match. No Lean proof sources changed.
- 152-candidate V10 inventory commit 6bb1b514e61fc92ea4549d5d6c9e1fbbd70c9733 SHA256 2b2f7c8bf9d32e8e06da570ba29ec0625e4a91c16ffb4d92cc411e30bab0a891.
- Full exact replay audit run 49810520503 success, artifact 17004808057 SHA256 d2ec5f9c6ec2eb0550d886fe95bfcf59a9e2872fff24e15fd0f839383f79022d. 153/153 pinned ZIPs downloaded (152 candidates + source preflight, 1,249,083,238 bytes). 11816/15032 source and dependency object hashes closed, no absent archives or dependency conflicts among matched modules. Exact NOT_READY residual 3216 = 983 + 1254 + 977 + 2 endpoint modules. No unexpected missing source or dependency outside the three running cases and two endpoints. This audit is not a new Lean kernel check.
- Endpoint-only guarded adapter commit bc7ceeaf5c084f91add3f0c794cf838778ccbca6. Syntax, precise transformation anchors, generated driver, original 9 GiB enforced cap, and original OMA guard preserved; tested rejection of NOT_READY manifest. It rejects any fresh build of a previously accepted prerequisite. End-to-end Lean run not yet performed. Final memory/time fit not yet known.

## Three remaining jobs live
|case|last emitted checked/reused|closure|remaining|run|
|---|---:|---:|---:|---:|
|23_23|1498|2481|983|49784832533|
|23_24|959|2213|1254|49784836546|
|23_26|1147|2124|977|49784824422|

All observed in progress in actual Lean verification step; not stopped or changed. Exact final replay only when all 15030 prerequisite modules are hash-dependency-closed. The final two archived endpoint Lean checks, axiom audit and OMA guard remain to be completed; no official submission was made.

## Rectangular H3 separate work
Recent checked research commitments: 786ef8f438d3fedd08f833d8c4713b9ac3e8f9b1 (`denominator_le_four` gives actual GridSpan for Strict triples with 1<=q<=4 and c dividing qR); 224f79a2ebea3ae2bf5a8a128e34ec7d79ea0c39 (unbounded-q ribbon under explicit hypotheses, 5 sheared kernel replays, 4 outstanding short literals; plane-to-test bridge). These are partial unconditional/conditional domain results, not an official unrestricted H3 kernel proof. No edits to that separate branch.
