# D2 final endpoint (4,27,72;77) — rolling handoff, 0330
Locked D : GF5.Data 4 27 72 77 5 31 uses the same marks and matrices; target RectangularH3.Packed5.GF5ShardF42772.exact_grid : GridSpan 4 27 72 (expected 4 27 72), then actual P37→P38 (root only). Neither is accepted.
0203 baseline 1a117c2175bf24c9810007e0c5c6b8d45762aa87, General42772-0203.tar.gz SHA256 33a994982030d616d953fab1e6891759f9c8f0cdd12ddd89acf41a68e2e4344b; 25 exact base receipts restored, not recompiled. Pending source at same commit, 0134 archive GF5-42566-Progress0134.tar.gz SHA256 9eb83883b7ce28708eacead23b720da1fb9ddf7ef4d6705014bbd813451f691d. Lean4.33.1/Mathlib/foundation pins and executable settings in sealed ENVs. No lost 0245 observations counted as acceptance.

| Seal | Immutable read-back commit | Modules/remarks |
|---|---|---|
| 0001 | 1bdd3ba212f3681169b86440faee72489cd6636d | C1Part8v0005, C1, C2 |
| 0002 | e21d13a211d58b1e662f29ced422ea02758b9e81 | C3–7 |
| 0003 | 3dd889af67809b1b7c5d24e398d2ca7730680284 | C8–12 |
| 0004 | b2f87eeef1b7ab72a204541b5fd020562dda4a28 | C13–17 |
| 0005 | 5f579835822cc7efc2275aa88e2be3b444509470 | first inverse products, actual hQS/hD, C18–20 |
| 0006 | a5a56f93de43fc8b1217ac7699b0a1ab53cca53f | C43Part1–5v0330 numeric only |
| 0007 | 6e5add4ea94d62bf1e932f05f4c98ff8cae57c99 | physical radial readback, actual hQR/hRad, C21–23 |
| 0008 | 49b571ded34ac6f4f09bda9c1b9306054897e2a8 | C43Part6–10v0330 numeric only |
| 0009 | 03b69725befbf427a801c47144343f1ce2b0926c | C43Part11–14v0330, physical link_don |
| 0010 | e7745c048576744efef581ffa276cfbc31b5bbd4 | actual hDonor |
| 0011 | 39642b9292b9669faf610dc95a8814eaeb8732ee | P0–4 exact symbolic bodies |
| 0012 | 4d1ea1283d4bde1c5eb5dbe126e3531bb5bde2c7 | C24–28 |
| 0013 | d41ea97d183b593f61fbea4687ed9fe6a921fbec | C29–33 |
| 0014 | 3254141fac74545cdcb4224a0072a054f991436c | C34–38 |
| 0015 | 26064cb7435c61f49d11ad88f11a34936d26f9a1 | C39–42, C43Part0v0330; final paired snapshot |

Each remote archive D2-42772-0330-NNNN.tar.gz contains hashed source/object, strict+named axiom log, independent kernel log, .accepted receipts and ENV. Project foundation independent object seals 46f2a1f2dfc0fa9bd16ed8c3085071c50f9236f5 and 5a9780593c16887761d43813c9441bf213ea4516. On restart, hydrate and verify hashes, do not replay passed certificates. Use one lock, bounded Strict/K, ≤5 modules each only after immutable verified remote read-back of prior batch.
Staged exact re-partition renderer prepare-symbolic-0330.py uses same pinned 0134 source, refuses replacing accepted outputs; use it in clean replay staging. replay-core-batch.sh accepts full names (e.g. GF5ShardF42772C29); replay-physical-batch.sh accepts full names and exact extras from diagnostics/PHYSICAL-EXTRA-LEAN-PATH. No ProductsAll, C43 aggregate or declaration-empty VQR needed. Grid proof body byte-identical to 0134, imports exact actual fields directly. diagnostics/plan-42772-0330.py is only an import traversal. diagnostics/verified-frontier-42772.py inventories local hashes. Exact four missing field types in diagnostics/UNSUPPLIED-42772-0330.md.

## Final receipt-derived snapshot and restart (B15 seal)
B15 seal SHA256 c1f88d9d5f2b57f8c0ea34968ad2f6444dd2d495b5256afebaf4a012c181baf6 (55,841 bytes). Immutable B15 read-back confirmed (5 receipts, 26 files byte-for-byte). No subsequent verification launched.
69 new Strict+independent kernel receipt pairs; 25 acknowledged historical objects restored without rechecking. Pinned whitelist for physical conclusions: propext, Classical.choice, Quot.sound.
Next: C43Part15v0330, C43Part16v0330, C44 and early symbolic P5Part0v0005/P5Part1v0005 (exact independently needed sources), then bounded source-traversal batches. C43 monolith not required even after all seventeen separate parts pass. No new P38 integration until actual unconditional exact_grid passes.

~~~
contiguous C0–42 later full C: []
split C43 parts: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
symbolic P modules: P0,P1,P2,P3,P4
actual S+K verification objects: ActualDonor0330,ActualInverses0330,ActualRadialPair0330
actual fields: hQS,hD,hQR,hRad,hDonor
missing fields: hHG,hHS,hG,hOwn
all restored and newly accepted objects: 94
Grid receipt: False
GF5ShardF42772PhysicalRadialReadback0330 0 
GF5ShardF42772ActualRadialPair0330 0 
GF5ShardF42772PhysicalDonorReadback0330 0 
GF5ShardF42772ActualDonor0330 0 
GF5ShardF42772VG 26 C43Part15v0330,C43Part16v0330,C44,FixedPackedCombinators0330,P16,C45,C46,C47,P17,C48,C49,C50,C51,P18,C52,C53,C54,P19,C55,C56,C57,C58,P20,C59,P21,VG
GF5ShardF42772VHG 25 P10Part0v0005,P10Part1v0005,P11Part0v0005,P11Part1v0005,P12Part0v0005,P12Part1v0005,P13,FixedPackedCombinators0330,P14,P15,C43Part15v0330,C43Part16v0330,C44,P16,P5Part0v0005,P5Part1v0005,P6Part0v0005,P6Part1v0005,P7Part0v0005,P7Part1v0005,P8Part0v0005,P8Part1v0005,P9Part0v0005,P9Part1v0005,VHG
GF5ShardF42772VHS 25 P10Part0v0005,P10Part1v0005,P11Part0v0005,P11Part1v0005,P12Part0v0005,P12Part1v0005,P13,FixedPackedCombinators0330,P14,P15,C43Part15v0330,C43Part16v0330,C44,P16,P5Part0v0005,P5Part1v0005,P6Part0v0005,P6Part1v0005,P7Part0v0005,P7Part1v0005,P8Part0v0005,P8Part1v0005,P9Part0v0005,P9Part1v0005,VHS
GF5ShardF42772VOwn 35 P10Part0v0005,P10Part1v0005,P11Part0v0005,P11Part1v0005,P12Part0v0005,P12Part1v0005,P13,FixedPackedCombinators0330,P14,P15,C43Part15v0330,C43Part16v0330,C44,P16,C58,C59,P21,C60,P22,C61,P23,C62,P24,P25,P5Part0v0005,P5Part1v0005,P6Part0v0005,P6Part1v0005,P7Part0v0005,P7Part1v0005,P8Part0v0005,P8Part1v0005,P9Part0v0005,P9Part1v0005,VOwn
GF5ShardF42772Grid 56 C43Part15v0330,C43Part16v0330,C44,FixedPackedCombinators0330,P16,C45,C46,C47,P17,C48,C49,C50,C51,P18,C52,C53,C54,P19,C55,C56,C57,C58,P20,C59,P21,VG,P10Part0v0005,P10Part1v0005,P11Part0v0005,P11Part1v0005,P12Part0v0005,P12Part1v0005,P13,P14,P15,P5Part0v0005,P5Part1v0005,P6Part0v0005,P6Part1v0005,P7Part0v0005,P7Part1v0005,P8Part0v0005,P8Part1v0005,P9Part0v0005,P9Part1v0005,VHG,VHS,C60,P22,C61,P23,C62,P24,P25,VOwn,Grid
Totals from available standardized wall records only: audit=37.465s peak=3128932KiB kernel=213.229s peak=2782620KiB strict=421.814s peak=3161708KiB
~~~
