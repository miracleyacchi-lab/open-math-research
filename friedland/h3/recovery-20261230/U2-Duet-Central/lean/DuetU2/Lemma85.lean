import DuetU2.Lemma85Small
import DuetU2.Lemma85Large

/-!
# 補題8.5 第二主張（第8.37〜8.43節）

`l < P`、`n = d + 1 < K`、(70) `min(K, ⌈Pn/l⌉) + 3 ≤ p` なら、(69) の族の張る次元を
`min(Pn, Kl)`（一般の階数の上界）にできる。`P ≥ 2l` は `lemma85_large`、`P < 2l` は `lemma85_small`。
-/

namespace RectangularH3.DuetU2

open Module Submodule

/-- **補題8.5 第二主張。** -/
theorem lemma85_second {p P K l d : ℕ} (hp : p ≤ P) (hl : 0 < l) (hlP : l < P) (hnK : d + 1 < K)
    (h70 : min K ((P * (d + 1) + l - 1) / l) + 3 ≤ p) :
    ∃ (s vv cc : Fin P → ℂ) (Y : Fin P → Fin K → ℂ) (z : Fin P → Fin l → ℂ)
      (W : Submodule ℂ (Fin p → ℂ)),
      Function.Injective s ∧ finrank ℂ W = d ∧
      min (P * (d + 1)) (K * l) ≤ finrank ℂ (span ℂ (family69 hp s vv cc Y z W)) := by
  by_cases h2l : 2 * l ≤ P
  · have hKc : d + 1 < (P * (d + 1) + l - 1) / l := by
      have h1 : (d + 1 + 1) * l ≤ P * (d + 1) + l - 1 := by
        have : (l + 1) * (d + 1) ≤ P * (d + 1) := Nat.mul_le_mul_right _ (by omega)
        have e : (d + 1 + 1) * l = l * (d + 1) + l := by ring
        have e2 : (l + 1) * (d + 1) = l * (d + 1) + (d + 1) := by ring
        omega
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) ((Nat.le_div_iff_mul_le hl).mpr h1)
    have hm := lt_min hnK hKc
    exact lemma85_large hp (by omega) hl h2l (by omega)
  · exact lemma85_small hp hlP (by omega) hnK h70

end RectangularH3.DuetU2
