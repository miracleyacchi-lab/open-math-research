# 研究資料の移管状況（2026-12-03 JST）

## GitHub 反映済み

- [192ef99](https://github.com/miracleyacchi-lab/open-math-research/commit/192ef995828b14d2af0ecdbcce432c74837cd1c5): このチャット由来の研究原稿28件、Lean原本13件。
- [bf15d58](https://github.com/miracleyacchi-lab/open-math-research/commit/bf15d586e484ff414a2176fa3789406dd7a36a09): ライブラリ由来の追加Lean原本27件。
- 上記の原本68件は元資料とGit blobハッシュが一致し、リモートのコミット・ツリーを確認済み。索引も保存済み。

## 一括移管パッケージ（未反映分を含む）

`OPEN_MATH_RESEARCH_IMPORT_20261203.zip` は別途配布するオフライン移管用ZIP。24,099,752 bytes。
SHA256: `504b47548558a5afa7b01d96eb207a56ab37f04420f0dbb6fb71fb281b4a2ea1`

対象4,680パス、2,818種のバイト列、Lean566パス（異なる内容321種、旧版・参考ソース含む）。ZIPのCRC、SHA256、Git blobハッシュ、およびローカルGitでの取り込み・衝突保全・ステージ検証を実施済み。リモートへの一括反映は未実施。取り込み後の索引は各問題ディレクトリの RESEARCH_ARCHIVE_INDEX_20261203.md と LEAN_ARCHIVE_INDEX_20261203.md を参照する。

旧リポジトリはContents APIが429。次の3原本は今回の回収範囲に含まれない。

| 未回収原本 | 旧リポジトリの固定コミット |
|---|---|
| diagnostics/SevenSquareSeedLink.lean | de4c0efe6f5b15b0994c9d4acdd21c450c700c8e |
| diagnostics/SevenSquareCrossStandalone.lean | de4c0efe6f5b15b0994c9d4acdd21c450c700c8e |
| diagnostics/GaleTwoRowRounding.lean | 55ac78f4c7d919100f3ffb66b96c2a7f1a8fb81f |

この移管は原本・証拠保全であり、新規のLeanコンパイル合格や未解決予想の解決を意味しない。既存のResearchVerificationとCIは変更しない。旧版・未検証候補はアーカイブに置き、正式提出前に個別に検証する。
