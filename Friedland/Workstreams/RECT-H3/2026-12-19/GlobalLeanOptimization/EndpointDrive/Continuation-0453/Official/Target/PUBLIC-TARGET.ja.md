# 公開定理の実定義と公式消費型（出典照合）
固定ソース: https://github.com/lefttosolve2/open-math-agents/blob/d4dc94a8d6374a9a0985765b85b91047dd55b1d3/reductions/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.lean#L117
親ファイル SHA-256: f73f500e158ce70add72b90af8320f6ff91f714afa68f1f22ca9d8b109c98c4a
完全修飾名: OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1.H3

公開定義の式を直接取得し、空白と ℕ/Nat の表記だけを正規化して
固定 Target.lean の H3Exact と文字列一致を確認した。既受理の
h3_exact_public_shape_0245 の範囲を維持。新しい公理や証明は作っていない。

def H3 : Prop := ∀ a b c : ℕ, 4 ≤ a → a ≤ b → b < c → c < (a-1)*(b-1) →
    let r := a*b*c ⌈/⌉ (a+b+c-2)
    let D := 2*(a*b*c)+1
    ∃ x : Fin r → Fin a → Fin D, ∃ y : Fin r → Fin b → Fin D, ∃ z : Fin r → Fin c → Fin D,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
        ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i*(((y t j).val : ℂ)*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(v t j*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(((y t j).val : ℂ)*w t k))

P37: RectangularH3.Backwards107.official_after_g29_and_d2_42566_0203 :
  H3Exact ↔ Ends scopeAfterG29D2425660203

Goal a b c := GridSpan a b c (expected a b c)。
Ends P := ∀ a b c, Strict a b c → P a b c → Cap P a b c → Goal a b c。
Cap P a b c := c + 1 < Upper a b → P a b (c+1) →
  expected a b (c+1) ≠ expected a b c。
afterHit P hit a b c := P a b c ∧ Cap P a b c ∧ ¬ hit a b c。
afterHit が旧Capを保存するので、最新Capだけで旧Scopeを近似しない。
最新根からの未消費の全称義務はこの逐語の範囲。論文旧枝の件数を
残存数に読み替えない。P37で第二欠損の唯一の残余は (4,27,72) であり、
点の GridSpan は受理済み。ただし P38 の公式消費は別である。
