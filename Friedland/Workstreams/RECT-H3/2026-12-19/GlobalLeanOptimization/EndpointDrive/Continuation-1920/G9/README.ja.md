# G7：同一実stacked chart の残余分岐の固定有限族

既受理の1854の初期rank有限族、1828の同一元配置の左右stackedピボット、
1732の実残余非退化性は再検証しない。元証明は
`Friedland/Workstreams/RECT-H3/2026-12-15/parity-free-star-routing/PROOF.md` §1。
v16の §8.34 定理8.4/§7.32（t=3の狭い別の十分条件）を以下の
実チャート全射性の代用にはしていない。

- `g7_choose_actual_symbolic_diagonal`：非零の実左残余は、
  同じ実右stacked chartの元列の補集合に非零の対角係数を持つ。
- `g7_path_map_representative` と `g7_path_map_symbolic_test`：
  元ピボットで逆積した代表と実対角係数の式は、旧変数を新環に
  入れる準同型でそのまま輸送できる。点ごとの式の選び直しは不要。
- `g7_appended_representative_readback`：元stacked chartの補集合
  だけを追加変数にして、任意の実代表を完全に復元する。
- `g7_fixed_paired_right_template`：選んだ1つの実右ピボットを、
  数値点の選択より前に固定した分母で可逆化し、全ての許容評価点で
  同じ数式から右側の実代表全体を復元する。
- `g7_finite_paired_extensions`：先に選んだ左代表の有理式を維持。
  実右補集合に属する全ての対角pivotを固定有限索引とし、
  右オフピボット変数のみ追加する。元有理係数すべての評価も維持。
- `g7_four_residual_extensions`：両零、左のみ、右のみ、
  双方の4枝を、固定された有限索引で一度に扱う。同じ元stacked
  chartを使い、任意の実残余対で被覆、旧係数の値を維持する。
  `g7_residual_slot_books` は左・右の実stacked pivotの補集合を
  次元 r−p−q のラベルに対応し、双方非零枝の右スロットは r−p−q−1。

## 残る最終入力

この一段は **残余対** のみ。旧中心への p+q の自由liftと元の
radical lift A+B−2r を同じ有理経路上で元のラベルへ持ち上げ、
先行する全配置の文字通りの座標を保って有限帰納し、固定有限族 C
に全悪配置を含めることが必要。自由変数の総数を同じ全チャートで
G8の厳密な次元不足に結び、共有橋は一度しか控除しない。
`donor_common_avoids_finite_charts` の `m : C → Nat`、
`hm : ∀ c, m c < n`、`d : ∀ c, MvPolynomial (Fin (m c)) K`、
`hd : ∀ c, d c ≠ 0`、`f : ∀ c, Fin n → Localization.Away (d c)`
に対する全悪元配置の点ごとの被覆が未完。G2の残余線を消す同一
実橋を元の同一受信点に与える必要も残る。

既存 `RectangularH3.ThirdG9.grid_of_g9_literal_star_matrix` の
未供給仮定はそのまま
`hzero : Function.Surjective ((g9LiteralStarMatrix x y base extra order picks).map
  (eval (fun _ => 0))).mulVec`。無条件GridSpan・公式除外なし。
受理状態は VERIFIED.tsv.md・*.accepted を参照。

## 1920の停止時点

4モジュールを厳格Lean・独立カーネルで受理。数式ごとの正確な状況は
`VERIFIED.tsv.md`。有限paired合成は Strict 22.034、22.028、
明示的な各符号の選択に変更後も22.042秒で watchdog（終了124）。
対応ピーク838,528、838,524、838,532 KiB。Leanの意味論的エラーは
出力されておらず、原因と数学的正しさは未確定。Kは未実施。
全四枝のコードはこの合成を import するため未試験。次の検証は
固定テンプレートの実選択部分、旧座標評価の運搬部分、可変
直和インデックスの組立部分を小さく切り分ける。既受理の局所テンプレート
を再検証する必要はない。上限変更なし。
