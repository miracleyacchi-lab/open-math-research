# 研究資料の移管状況（2026-12-03 JST）

## GitHub 反映済み

- [192ef99](https://github.com/miracleyacchi-lab/open-math-research/commit/192ef995828b14d2af0ecdbcce432c74837cd1c5): このチャット由来の研究原稿28件、Lean原本13件。
- [bf15d58](https://github.com/miracleyacchi-lab/open-math-research/commit/bf15d586e484ff414a2176fa3789406dd7a36a09): ライブラリ由来の追加Lean原本27件。
- 上記の原本68件は元資料とGit blobハッシュが一致し、リモートのコミット・ツリーを確認済み。索引も保存済み。

## 一括移管パッケージ（反映完了）

`OPEN_MATH_RESEARCH_IMPORT_20261203.zip` は別途配布するオフライン移管用ZIP。24,099,752 bytes。
SHA256: `504b47548558a5afa7b01d96eb207a56ab37f04420f0dbb6fb71fb281b4a2ea1`

対象4,680パス、2,818種のバイト列、Lean566パス（異なる内容321種、旧版・参考ソース含む）。ZIPのCRC、SHA256、Git blobハッシュ、およびローカルGitでの取り込み・衝突保全・ステージ検証を実施済み。重複排除版 V2 で取り込み、[移管コミット eb72d66](https://github.com/miracleyacchi-lab/open-math-research/commit/eb72d6688de4a98d711068be4af643e7687b3dca) を main に push 済み。ローカル検証では2,655固有原本と5管理ファイルを追加、既存163原本を再利用、1,862重複パスを対応表に保持、2,818固有原本を全てカバー。既存ファイルの上書きなし。GitHub の当該コミットの非切断recursive treeを読み戻し、2,973ファイル・2,973固有blob、364 Leanファイル・364固有blob、完全重複0件を確認。リモートの全原本のバイト単位再検証ではなく、ローカルの移管検証とリモートのコミット・blob重複照合を区別する。

- [重複排除移管概要](DEDUPLICATED_IMPORT.md)・[旧パス対応表](DEDUPLICATED_PATH_MAP.json)
- [Friedland 索引](../../Friedland/DEDUP_RESEARCH_INDEX_20261203.md)・[Erdős 1052 索引](../../Erdos1052/DEDUP_RESEARCH_INDEX_20261203.md)・[その他の問題索引](../../OtherProblems/DEDUP_RESEARCH_INDEX_20261203.md)
- 歴史的な旧相対パスに依存するコードの再現には元ZIPから別ディレクトリに原配置を復元する。重複排除の索引は証明の数学的同値性やLeanコンパイルを保証しない。

旧リポジトリのContents APIが429だったため、従来の記録では次の3原本が未回収。今回のリモートtreeにも同名パスは見つからなかった。別名aliasを含めた原本一致は未確認。

| 未回収原本 | 旧リポジトリの固定コミット |
|---|---|
| diagnostics/SevenSquareSeedLink.lean | de4c0efe6f5b15b0994c9d4acdd21c450c700c8e |
| diagnostics/SevenSquareCrossStandalone.lean | de4c0efe6f5b15b0994c9d4acdd21c450c700c8e |
| diagnostics/GaleTwoRowRounding.lean | 55ac78f4c7d919100f3ffb66b96c2a7f1a8fb81f |

この移管は原本・証拠保全であり、新規のLeanコンパイル合格や未解決予想の解決を意味しない。既存のResearchVerificationとCIは変更しない。旧版・未検証候補はアーカイブに置き、正式提出前に個別に検証する。
