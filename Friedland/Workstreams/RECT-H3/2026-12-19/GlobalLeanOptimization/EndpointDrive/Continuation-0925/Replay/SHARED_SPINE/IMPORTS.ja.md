# Case 3a: 標準の入口と、依存削減の実測

固定 Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`。標準名 `Complex.isAlgClosed` は `Mathlib.Analysis.Complex.Polynomial.Basic` に定義される。名前を置き換えたり、同名宣言を再定義したりしていない。

`case3a_complex_alg_closed_0925 : IsAlgClosed ℂ` は固定Mathlibと同じ Liouville の論証を、その論証が使う4つの import に限定した別名の通常Lean証明。依存のうち未使用の Galois 群関連等を除いた。通常 strict 4.879秒、公理監査1.969秒、独立3.126秒、最大RSS3,187,448 KiB（公理監査込み）で合格。公理は propext、Classical.choice、Quot.sound。

ただし、この証明と固定 legacy 幾何の実消費は interpreter memory_exception。観測ピーク3,530,076 KiBと、標準名の構成で観測した3,566,044 KiBより小さいが、合格していない。定理本体・標準公理以前の環境サイズの問題。公式 root の合格、無条件 Valid が受理された証拠、または公式除外ではない。

独立のヘッダー解析：単独FTAは元の2,811名→短縮2,766名。削減される元の依存44に加え元の leaf 自体を別名のモジュールに置き換える。旧幾何を合成すると44のうち24が戻り（生オブジェクト約11.074 MiBの純削減）、最新の A17 公式根も合成すると41が戻る（生オブジェクト約0.786 MiBの純削減）。これはヘッダーからの合併集合の推計で、RSSの予測ではない。Hash済みの既存幾何、378件の標準復元、Nat算術、監査合格を再検証しない。
