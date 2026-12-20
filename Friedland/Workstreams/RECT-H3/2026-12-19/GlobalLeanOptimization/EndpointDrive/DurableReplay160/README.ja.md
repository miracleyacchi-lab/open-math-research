# 長方形H3・再開単位（第4版据え置き）

合格の判定は研究用。公式提出・命題変更なし。raw-pass は原 strict / 独立カーネル / 明示出口の公理監査がそろう。observed は当時合格を観測したが原ログまたは再利用成果物に欠ける。

1. 保存した研究コミットから lean-toolchain と lake-manifest.json を復元する。Lean 4.33.1、mathlib 0df444a360eaa60ab8c11dca51a86af692955474、Batteries 4488d40d070b9700d4d5a6aa342f0d40c31b2a2d、formal_conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53。依存のバイナリキャッシュがなければ必要な import のみをビルドし直す。
2. 固定プロジェクトから lake env python3 replay_unit.py を実行。ソース・必要な証明書/依存成果物 (--input, 複数可)・再生成手順 (--recipe)・区間 (--position)・全出口宣言 (--decl, 複数可) を指定する。共有ロックは全キューで同一パス、MemAvailable 4,450,000 KiB以上、Lean 1スレッド/3350 MiB。
3. raw-pass のフォルダはソース・.olean・生ログ・公理一覧・入力・再生成手順・SHA-256を含む。同じキーの再開ではハッシュ照合して検証を飛ばす。GitHubへの保存とコミットの読戻しは別に確認する。未合格・中断の一時フォルダは合格扱いしない。
4. 第三ギャップの対象は RecoveryAndFiniteCoverage/ThirdGap/residual160.tsv の歴史的有限負枝の残り。既存223とWing 4を除く。split_third_residual.py により保存済み55元入力から、160件ちょうどを覆う61小バッチ・23合成を生成する。ThirdFiniteAllocationGridResidualNext と ThirdArchiveWithResidualNext は実幾何とArchiveへの統合原稿。公式全域の無条件証明ではない。
5. G29の0–63には保存済み原ログがある。64–127の合格観測はあるが原ログ未回収。再利用成果物が見つからないときだけ最小の32行×2を再検証する。34/38の既存出口とは分ける。
6. CENTERED幅(26,103)統合は合格観測と同一ソースSHAあり、旧生ログなし。再検証しない。4新幅は実Planを共有する生成原稿、未検証。
7. BANDは最初の端点の136数値行列の検査と、Leanでの実係数の一致・核完全性・無条件GridSpanを区別する。Reduced tailは28の既存合格を保持、610実幾何とOUTER全受信先は未完。
