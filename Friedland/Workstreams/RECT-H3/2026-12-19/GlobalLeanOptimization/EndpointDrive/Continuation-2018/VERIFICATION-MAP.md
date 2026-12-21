# 検証・再開索引
基準：5e6a34c389ddfbf2c7885c75732a4d565b36969a。最終目標は `OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1.H3` の無条件証明。凍結した19:20の累積根・第4版・統合稿は変更しない。

- 受理単位の一覧とソース・.oleanハッシュ、純Strict / K時間、ピーク、公理： `ACCEPTANCE.tsv`。（受理数は完了率ではない。）
- 個々のStrict/K原ログと完全なSHA-256：各サブディレクトリの `*.accepted`、`Verified/SHA256SUMS`、または `G29/Next*/log/*SHA256`。ガードログから待機と保持を分離する。標準3公理以外のものを受理しない。
- バイナリを含む再生資料： `Archives/`。分割のある場合は `part00`, `part01`, … を名前順に連結し、`ARCHIVE-SHA256SUMS` に対して連結後のファイルを照合する。受理済みは再計算せずハッシュ照合のみ。
- 公式残存義務： `Audit/RESIDUAL-MAP.ja.md`。新しい一般切断の厳密型は `General/Verified/OfficialAfterHigherStaticBudget2018.lean`。同一根に続く有限切断の有無は `STATUS.ja.md` を参照。
- 論文の適用条件と旧7.32への依存： `Audit/V16-DEPENDENCIES.ja.md`。数値行列・候補の支配性・元接列全射・無条件公式切断を分離する。
- 独立カーネルの入力は同じ厳格オブジェクト（SHA照合）。Lean4.33.1、-j1 -M3350、warningAsError、Strict22秒、K17秒、共有ロックと4,450,000 KiBのメモリ床を維持。失敗ログ、未実行ソース、生成だけのデータは受理に計上しない。
