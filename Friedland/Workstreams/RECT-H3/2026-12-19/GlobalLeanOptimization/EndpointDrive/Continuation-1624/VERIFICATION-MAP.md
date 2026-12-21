# 検証・再開地図

基準: `7137da72dbd83301a09a7a66964c48a3748bd5a5` / Continuation-1552。第4版・統合稿・既受理証拠は変更しない。残存域の定義・同値は `RectangularH3.Backwards107.official_after_a17_fifth_d9_and_d7_1104`。

- `ACCEPTANCE.tsv`: 当回の source/object/strict/kernel の SHA-256 と実測。axioms列の「no audited declaration」はデータや内部部品のログに個別の公理印字がないという意味。最終公開宣言はその公理付きログで判断する。
- `BAND/`: 方式Aの固定逆候補、旧B16の再利用、各行の組立、120全行の最終消費。既受理の実腕・実対を再検証しない。
- `D8/`: 57標点の実二腕。正式な標点数には `D8ArmDone*` の封印済み結果だけを算入。
- `D8Mixed/`: 同じHの大小縮約。数値行列・算術等式・実係数の全称式は区別する。
- `G29/`: 936分割データの生成・照合・実再帰・観測・境界・Padé。正式な時点は Actual と Prefix の両方による。
- `Higher/`, `G9/`: 実配置の幾何。個々の正確な残存仮定と型は各READMEとソース。
- `Endpoints/`: 最新残存域との共通部分を証明。公式除外そのものは無条件 GridSpan を実消費した公式同値のstrict/独立合格のみを指す。

アーカイブは `ARCHIVE-SHA256SUMS` で封印。GitHub上で分割されたものは `.part00`, `.part01`, … の順に連結してから照合・展開する。アーカイブには未受理の再開用ソースと失敗の診断も含まれるので、ファイル存在だけで受理と扱わない。`audit-checkpoint.py` は検証を再実行せずハッシュと成否ログのみを照合する。
