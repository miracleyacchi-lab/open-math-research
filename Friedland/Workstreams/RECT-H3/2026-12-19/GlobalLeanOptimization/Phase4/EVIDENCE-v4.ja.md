# 第4版：数値追試と証拠の強さ
## CENTERED paired
独立の算術受理調査で、元の pinned packet は **候補マスクの生成**にのみ使用し、その返した荷重を証拠とせず、実ラベルに対する prefix incidence、配送和、隣接の逆順重複容量を計算した。28,335形式、983,129ドナー／受信先。実際に重なる受信先は772,926、重複位置24,565,863、等号3,057。重複を単調な端点ガードの二分で照合した測定は799,716個の受理区間（10,599 singleton、全試行826,506）。これは算術追試であり、Lean の検証結果・時間見積ではない。元の候補生成器は `REUSE-PINS.tsv` の 2026-12-16/fortyeight-and-hall-windows/centered.py、SHA-256 `854d4d46dcd421e5ff2ecd5a37ed56b760e5ec8360c71b9ea55fbfffb822eac5`。同梱 `check_centered_acceptance.py` では prefix 版と、`--raw` の実ラベル列挙版を選べる。計測した二分区間数はこの同梱スクリプトの出力ではなく、別の同一データに対する算術計測。Lean 化では候補生成器を検証するのでなく、受理の反映と被覆を検証する。

 
既存点 886 は Uniform 152、Nonuniform 15、Overlay 718 と TightFinal146 の1点。前3者で各配列の (a,b,c) が排反、最後は別。これを除いた27,449は「他の一般定理の効果を引く前」の paired 候補。tight 診断の998形式と局所の min(Kp,Ks)≤d がある289形式は同じ集合ではないため混同しない。
 
## 資料の読み方
- `FINAL-DESIGN.ja.md`：終了した設計、証明した接続、A/B/C/Dの状態、実負荷の比較。Cの出口は未証明。
- `TASKS-HANDOFF.ja.md`：次回承認後に渡す6件の指示。研究担当や別チャットへ実際には送っていない。
- `ELEVEN-HANDOFF.ja.md`：反例、exact 曲線、同じ実記録で未確定の条件。
- `REUSE-PINS.tsv`：取得済み公開 Git blob のパスと版。basename の近さやファイルの存在を kernel 合格とはしない。定理ヘッダは第3版 `TYPES-v3.ja.md`、実際の証拠強度と source/import pin の差は第2・第3版の索引も参照。
- 第4版に Lean ファイル、既存証明の編集、公式 submission/PR は含まれない。公式条件は第3版の固定チェックに従い、包装を試す段階で最新の対象 ID と規約を再照合する。
