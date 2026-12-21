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

## 0412 tranche (supersedes prior snapshot only below)

Original endpoint P37 root still live. All 0330 checkpoints frozen; no re-verification. Continue only after exact prior remote read-back. Static order in diagnostics/0412-BATCH-PLAN.tsv accounts for all 56 active dependencies from final B15, including first verified batch16 listed here. No new axioms or caps.

| New Seal | Immutable readback | Archive SHA256 | Exact accepted additions |
|---|---|---|---|
| 0016 | 07b6509b79178ccfaad5fc863deed050b829a7ca | 7b02d56b5b6377ddf443291708333016acba3e7e5de41f24d12e27f1c1892c90 | C43Part15/16v0330, C44, P5Part0/1v0005 |
| 0017 | 82d3e36158b232a5c04e246bb0e0afb7bf7c8009 | 120b418c8a4c746c7cee1f673703d9e8f4275c002b9570716f3721dbb79dee64 | P6Part0/1, P7Part0/1, P8Part0 |
| 0018 | cd99b763edc4e363ad5f617eb2e91f399628822b | 8b6a400e95a997f7ae04f49208b05af6ee653f81608be02d5ef23c5dfaf1b30d | P8Part1, P9/P10 Parts0–1 |
| 0019 | 1a46334a25305eb06f8696a4725467d60947f341 | 7550216e885a247a240f61f709bbb7a7ccf1b66bed429b82b58319d0014fcc30 | P11/P12 Parts0–1, P13 |
| 0020 | 36e146fca068de76b3e1ed92ecc0a3c3c627fffa | 40a0ed9617eb271e4059ceb42f13896c995a7ffbd5da052a6a8610e54015c507 | FixedPackedCombinators, P14–16, exact hHG |
| 0021 | 02033962f43f4fa78d253a66cc03689d7aa20c2f | 9db8024eacff4e3da3e4d382445d8a80f2f02ad41f76a5c31cb581bb958d9d2f | exact hHS, C45–47, P17 |
| 0022 | a72582ddaf76bcad1ef5917aabdecf6937b3bc73 | 2c41f22317233d5c2d61e11764b4fc38bf8494431a04f965f751f8528c5fc605 | C48–51, P18 |
| 0023 | 5c9dd2f4cea28adfc00538cc87cffc436a7412c9 | 78f00898e302732f75bb2b6154a1795c78ab41ec9f7336061923c70f4896f85e | C52–54, P19, C55 |
| 0024 | d1544c83e30de478dbf5c249362cd05497e23e5a | 9baee4bf3849dfe25cc34ba6c01b690e42169655757d21c31631b07d526656eb | C56–58, P20, C59 |
| 0025 | 5ab203864ca3c4d950d9483dfe283359c4bdead5 | 785aea4392cd1f12a99b486aca4b36ca07f10998be4675ab29f4f5914cd46f5e | P21, exact hG, C60, P22, C61 |
| 0026 | c747b2a6c70d59f27d68b22e30ca14f5844884dc | ea43fb000cfcaf9f03a7dc65c20cfe74fb6bac88f9d334d43b5b5481dcb8acc8 | P23, C62, P24, P25, exact hOwn |
| 0027 | 4942a965224ae6259ac6a951c529926b95e1a6b1 | ccb79a49a69aa43eb38509c0276a732302298d7999362aec903535cc56f2b854 | unconditional exact_grid, literal rank 77 alias |

## Final actual endpoint

All nine original physical fields consumed in `RectangularH3.Packed5.GF5ShardF42772.valid : GF5.Valid D`, preserving exactly the original configuration. 
- `RectangularH3.Packed5.GF5ShardF42772.exact_grid : GridSpan 4 27 72 (expected 4 27 72)` (pre-existing proof body remains byte-identical).
- `RectangularH3.Packed5.GF5ShardF42772.expected_4_27_72_eq_77_0412 : expected 4 27 72 = 77`.
- `RectangularH3.Packed5.GF5ShardF42772.exact_grid_77_0412 : GridSpan 4 27 72 77`.
- Source SHA256 f63e6fd73ca44745bdeea20d81ee68d524e36ca1336a5ffabe665f9835fd3db0; object SHA256 ffaf01477828a3f954206fe59ca77a85eade53b77df117e58342c23fea3670d1. Strict2.455s/3101064 KiB, independent K3.169s/2705468 KiB, named audit2.027s/3080912 KiB. Only propext, Classical.choice, Quot.sound. Immutable archive read-back 4942a965224ae6259ac6a951c529926b95e1a6b1, exact 6 files. Remaining exact Grid dependencies: zero.
- 56 new required S/K proof object pairs in this tranche, 69 prior remote checkpoints since starting recovery, 25 prior certified proof objects restored without replay. Strict258.469s, independent198.066s, audit79.396s total standardized accepted records across required 0412 batches, not wall time including shared-guard waits or publication.
- Optional C43 composite seal SHA256 b2e27ffde5ef2855d8eef2ff3715c0689cb94d6fe344d9b20755303376741323, 2242 bytes. Immutable read-back ee5a52d5be78b84313f20be1b9f8216d88c67950. This is 17 direct checked partition imports, zero new declarations. Strict0.356s/505780 KiB, independent2.042s/488720 KiB, audit0.352s/497572 KiB of all 36 original inherited axiom-free certificate equalities. No numeric recomputation. Kept out of the exact Grid dependency closure.
- P38 official integration is separate and was not run by this agent. No P38/official-exclusion claim from these receipts alone.
