# 標準 ℂ インスタンスと実際の Valid の型

固定 Mathlib: `0df444a360eaa60ab8c11dca51a86af692955474`。
標準導入: `Mathlib.Analysis.Complex.Polynomial.Basic` の `Complex.isAlgClosed`。
この固定版で復元した標準 Basic.olean の SHA-256:
`1ea1338e2f41878bd0b240f45ca1300d19667b075c009a18e155129af7d3c392`。

```lean
def Valid (hit : Scope) : Prop := ∀ {a b c}, Strict a b c → hit a b c → Goal a b c
```

`Goal a b c` は `GridSpan a b c (expected a b c)`。
`case3a_local_grid_abstract_0848` に新しい幾何仮定はなく、標準 ℂ インスタンスだけを実引数として供給すれば `Valid sharedSpineCase3aHighHit0848` の証明になる。公式合成は `official_case3a_high_reduce_0848` への一回の適用。両方の合格を分離しただけでは最終合成の合格ではない。
