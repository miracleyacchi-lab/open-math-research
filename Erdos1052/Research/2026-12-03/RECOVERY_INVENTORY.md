# December 2–3 conversation archive recovery
The previous main ledger was checked before migration. Commit 2f3f413d08bd0b551de10c9369923070c181e6c8 added 40 exact text members from eight bundles, including eight proof reports, eight Lean candidates, and small verification/pending/UCRT64 records. Commit 4e204237a2e889c5ed653732442c68a9021197ec added 10 further exact Lean blobs; two of the twelve additional candidates already existed by content, so they were not duplicated. These are archival files, not new verified declarations. All 20 locally available bundle topics now have exact Lean sources represented somewhere in the new repository as checked at these commits. This is not a claim that every older result or every proof file has been recovered.
 
A separate conversation attachment ERDOS1052_RECOVERY_20261203.zip has SHA256 acc0a813053a05f24f287f3f9c205b1796c39d965141884ecd62764670f28f8f. It contains the original 20 ZIPs, 289 member paths, 264 distinct Git blobs, the per-member SHA256/Git-blob inventory, and a local safe importer. All 269 entries of the original SHA256 manifests were checked; ZIP integrity passed. The importer was tested in a throwaway local repo: dry-run, apply, repeat idempotence, and refusal to overwrite a changed existing file. It makes no remote calls. Full original reports, scripts, and raw logs not represented by the exact files above remain pending until an exact-byte import is performed. No remote upload of the complete recovery ZIP is claimed.

| Original ZIP topic (all erdos1052_<topic>_<date>.zip) | Date | Original ZIP SHA256 |
|---|---|---|
| affine_source_cap | 20261202 | 831f954fa0c312522771ee936378a7e2ed00e216730793f73d7a3df656beaaab |
| anchor13 | 20261203 | 965f5758d828f455fd19a97a69ca277d812c6aacb799756db9390886e72f02a4 |
| charged_prefix | 20261202 | cb770e51ba669429c1d48f1fcb82c75af8744342313cfb7837378a6cd8111028 |
| cyclotomic_charge | 20261203 | eaecf1225f472b9b5bcdd30303e7a6aa34a57b30398d6f7118eeb0070459955b |
| frontier_gap | 20261202 | 33a384d69d889faae34b1fbf756e115c3d20623aef7264434114af4e30afabe9 |
| gap_growth | 20261203 | b7538c9a0b4e5c58546c3b1930d58974c40257ac27613ce9f91ac6bff8f1091d |
| mixed_tree_cap | 20261202 | 157c5656a95ae75fd5b25f486af9609e33b37d08902247f588bb5c453ab6220e |
| multiscale_cut | 20261202 | df76d35471b3e9ee917b7301f0b493ffeb9393972a09e9f9f8671b298427cfb3 |
| nested_divisibility | 20261203 | 81550dabed1dfcf8ab65772c087a16f839f9d33447a407da85510347fb56ae59 |
| packing_relaxation | 20261203 | 2f002d48d3ed469ca8a24c9db1b4edddb5f64c1b191036e2d62f9e76e07aa195 |
| persistent_core | 20261203 | b21b3e7632023a90f7a86f7391142f6fc43f91fd4a6c23ec3749c7a91a9fe29d |
| pruning_blocks | 20261203 | 193616e500e3c682c439d3fb6ed96400a3ce726c47bdbf9f85da203779340a23 |
| pure_half_gap | 20261203 | a2d88132228655c63bf6ed7f11ec525583f192439c3991639d02a769ec7cb902 |
| pure_prefix_cap | 20261202 | 95e952f33206c697134d1a57f0707ff9b64a18c0dd8c03969603d3b04c985502 |
| quotient_descent | 20261202 | 89e02fb58b3eb3b6b491593ef7995ca09e8dcd625732d9c384cc44a50b2978b2 |
| root_core_packet_cap | 20261202 | 7b62bd4d558d72f1cb4aadf7d1304248de3e656a08270559db246efdfa90101c |
| run_compression | 20261203 | 2f5dc5bc6b062d8b2df36e50ccf7429fc9f74f0880d71011b3cf14ab96781d5b |
| triple_quotient | 20261202 | 8b918b70adf4734e479314d6512d59d906f7f47b888a9edeb83971c448273bfa |
| two_charge_remainder | 20261203 | 23b21ff093dd325da419c5b4ae98b616820f5d088ec207f3f10e9296af900522 |
| valuation_skeleton | 20261203 | 9f065b0853b71ae354e9c3be6d03262eb266dc3ef219e458564cf7eb464333e3 |

Do not import the archives automatically into the Lean root. All new research is to use the new repository main and pinned verifier. The old repository remains the official submission environment.
