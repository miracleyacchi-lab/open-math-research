import DuetU2.Lemma85

/-!
# 第8.58節 一組の階数の下界 `A(x, l; P, n)`

第二・第三空間の次元を `x, l` にしたとき、基本点 `P` 個だけの組の列族 (69)（`n = d + 1`）の一般の階数は
```
A(x,l;P,n) = 0                                   (min(x,l) ≤ 0)
           = min(x,n) min(l,P)                   (P ≤ l または x ≤ n)
           = min(Pn, l max(n, min(x, P-3)))      (その他)
```
以上である（`abound_realized`）。第二行は補題8.5 の第一主張、第三行は `n` 次元で第一主張を使うか、
`min(x, P-3)` 次元で第二主張（(70) は `K ≤ P - 3` から従う）を使って `C^x` に埋め込む。
-/

namespace RectangularH3.DuetU2

open Module Submodule

/-- 下界 `A(x, l; P, n)`。 -/
def Abound (x l P n : ℕ) : ℕ :=
  if x = 0 ∨ l = 0 then 0
  else if P ≤ l ∨ x ≤ n then min x n * min l P
  else min (P * n) (l * max n (min x (P - 3)))

/-- **一組の階数の下界 `A` が実現される。** -/
theorem abound_realized {P x l d : ℕ} (hdP : d + 1 ≤ P) :
    ∃ (s vv cc : Fin P → ℂ) (Y : Fin P → Fin x → ℂ) (z : Fin P → Fin l → ℂ)
      (W : Submodule ℂ (Fin P → ℂ)),
      Function.Injective s ∧ finrank ℂ W = d ∧
      Abound x l P (d + 1) ≤ finrank ℂ (span ℂ (family69 (le_refl P) s vv cc Y z W)) := by
  obtain ⟨s1, v1, c1, Y1, z1, W1, hs1, -, hW1, -, hr1⟩ :=
    lemma85_first_lower (F := ℂ) (Kd := x) (l := l) (le_refl P) hdP
  by_cases h0 : x = 0 ∨ l = 0
  · exact ⟨s1, v1, c1, Y1, z1, W1, hs1, hW1, by simp [Abound, h0]⟩
  by_cases h1 : P ≤ l ∨ x ≤ d + 1
  · refine ⟨s1, v1, c1, Y1, z1, W1, hs1, hW1, ?_⟩
    simp only [Abound, h0, h1, if_false, if_true]
    calc min x (d + 1) * min l P = min P l * min x (d + 1) := by rw [mul_comm, min_comm l P]
      _ ≤ _ := hr1
  push Not at h0 h1
  obtain ⟨hx0, hl0⟩ := h0
  obtain ⟨hlP, hxn⟩ := h1
  by_cases h2 : min x (P - 3) ≤ d + 1
  · -- `n` 次元で第一主張
    refine ⟨s1, v1, c1, Y1, z1, W1, hs1, hW1, ?_⟩
    have hmax : max (d + 1) (min x (P - 3)) = d + 1 := max_eq_left h2
    simp only [Abound, hx0, hl0, or_self, if_false, not_le.mpr hlP, not_le.mpr hxn, hmax]
    have e1 : min P l = l := min_eq_right hlP.le
    have e2 : min x (d + 1) = d + 1 := min_eq_right hxn.le
    rw [e1, e2] at hr1
    exact (min_le_right _ _).trans hr1
  · -- `K = min(x, P-3)` 次元で第二主張を使い、`C^x` に埋め込む
    push Not at h2
    set K := min x (P - 3) with hK
    have hKx : K ≤ x := min_le_left _ _
    have hKP : K ≤ P - 3 := min_le_right _ _
    have h70 : min K ((P * (d + 1) + l - 1) / l) + 3 ≤ P := by
      have := min_le_left K ((P * (d + 1) + l - 1) / l)
      omega
    obtain ⟨s, vv, cc, Y, z, W, hs, hW, hr⟩ :=
      lemma85_second (le_refl P) (Nat.pos_of_ne_zero hl0) hlP h2 h70
    refine ⟨s, vv, cc, fun h (r : Fin x) => if hr : (r : ℕ) < K then Y h ⟨r, hr⟩ else 0, z, W, hs, hW, ?_⟩
    have hpad := family69_pad (le_refl P) hKx s vv cc Y z W
    have hmax : max (d + 1) (min x (P - 3)) = K := max_eq_right h2.le
    simp only [Abound, hx0, hl0, or_self, if_false, not_le.mpr hlP, not_le.mpr hxn]
    rw [hmax]
    calc min (P * (d + 1)) (l * K) = min (P * (d + 1)) (K * l) := by rw [mul_comm l K]
      _ ≤ _ := hr
      _ ≤ _ := hpad

end RectangularH3.DuetU2
