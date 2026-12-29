長方形 H3 / U4　同一の幾何データまでの復元と第24版補題7.24の二次小行列式（686）
2026-12-29 JST

公式の第四入力は Backwards107.YearEnd.RootPortFourth198 P。共有点側の既証明、U(P) ↔ U(Upper.Ridge.final668 P) は維持。高欠損全域と U4 全体は未完。
・Pending682 内の Verify681 と Middle682 の両検査が完了。比較スクリプトは旧13定理と追加の actualAll681 を照合。後者は 5374 組に対して Paper721ActualWholeAliasedBank1753 を任意の標点で実現する。
・Restore683 は追加 Mathlib も private で読み込み、旧97オブジェクトの必要宣言を実証明のままカーネルで再構築。書き出した Actual683.olean を leanchecker でも独立再検査。Roots683.log で元定理の依存公理は propext, Classical.choice, Quot.sound のみ。最初の公開部のみの試行の成果物は使わない。
・Peak684.extract684 が単射の破れから実際の最大点と全ての部分集合階数をもつ同じ w,p を取り出し、旧幾何の両評価を適用。peak684 は Table680 の任意の行について GridSpan が偽なら同じ記録が 2j≤w<j+(a−1) を満たすことを証明。j=k−1。5374組の GridSpan はまだ結論でない。
・Charts685 は旧 PaperPolynomialHyperplaneP60 と PaperTruePairPolynomialChartP60 の証明を再利用。Avoid686 は原点対全体で零の二つの積の差を排除する単一の非零多項式を構成。2(a+b)<r の下、任意の複素係数に同時に使える。第24版 §7.61 補題7.24 中の行列式の箇所。対から独立なリストを構成する段階、そのリストから (49)(50) に接続する段階、表外の全域被覆は別義務。

復元は同じブランチの Parity526 → Bands625 → Shared635 → High645 → Gap648 → Exchange668 → Limit680 を重ねた親ディレクトリ、元の input、未作成の絶対パスを指定。
  bash replay686.sh /parent /input /work/new686
同梱 work の全 PASS は元検査時のハッシュ。起動には Lean 4.33.1 と親パッケージ記載の固定 Mathlib が必要。オブジェクトのみを足す場合、親の LEAN_PATH の先頭に展開した work を置く。reference は読み合わせ用。親に含まれる他の旧ソースも参照。
