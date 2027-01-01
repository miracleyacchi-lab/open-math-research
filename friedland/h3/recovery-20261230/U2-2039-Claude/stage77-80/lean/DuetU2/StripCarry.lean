import DuetU2.Strip

/-!
# 区間定理の繰り越し版（第8.28節の帰納）

第8.28節では極限の差商区間の検査に、同じ連なりの前区間の「末尾の一つ前の係数」が一項だけ
余る。第8.27節によれば、前区間で理想の検査が成り立てばその係数は零なので、余分な項は消える。

ここではこの帰納を抽象的に示す。各区間 `m` の検査が「それより前の全区間の末尾の一つ前の列が
零なら理想の検査が成り立つ」という形で与えられれば、全区間で理想の検査が成り立ち、
覆われないマスが零なら全列が零になる（`strip_zero_carry`、`strip_zero_carry_of_eval`）。
-/

namespace RectangularH3.DuetU2

open Polynomial Matrix

variable {K : Type*} [Field K]

/-- 区間 `m` の末尾の一つ前の列。 -/
def penultCol (ℓ v q m : ℕ) : ℕ :=
  startCol ℓ (q * ℓ + v) m + width ℓ v q (startRow ℓ (q * ℓ + v) m) - 2

/-- 前向きの不変量：先行する区間の条件から、開始列の先頭 `o_m` 行は零。 -/
theorem strip_fwd {ℓ v q : ℕ} (hv : v < ℓ) (hq : 2 ≤ q) (β : Fin ℓ → K)
    (hβ : ∀ j, β j ≠ 0) (X : ℕ → Fin ℓ → K) (M : ℕ)
    (hcond : ∀ m, m < M → StripCond ℓ v q hv β X m) :
    ∀ m, m ≤ M → ∀ i : Fin ℓ, (i : ℕ) < startRow ℓ (q * ℓ + v) m →
      X (startCol ℓ (q * ℓ + v) m) i = 0 := by
  classical
  have hℓ : 0 < ℓ := by omega
  set p := q * ℓ + v with hp
  intro m
  induction m with
  | zero => intro _ i hi; simp [startRow] at hi
  | succ m ih =>
    intro hm i hi
    have ih' := ih (by omega)
    obtain ⟨G, hG⟩ := hcond m (by omega)
    obtain ⟨hA, hB⟩ := next_start (q := q) (m := m) hℓ hv
    rw [← hp] at hA hB
    have ho : startRow ℓ p m < ℓ := Nat.mod_lt _ hℓ
    by_cases hlt : startRow ℓ p m + v < ℓ
    · obtain ⟨hc, hr⟩ := hA hlt
      rw [hr] at hi
      by_cases h0 : startRow ℓ p m + v = 0
      · omega
      · have hw : width ℓ v q (startRow ℓ p m) = q + 1 := by
          unfold width; rw [if_neg h0, if_pos hlt.le]
        rw [hw] at hG
        rw [hc]; exact (interval_A hv hq β hβ hG hlt.le (fun i hi => ih' i hi)).2.1 i hi
    · obtain ⟨hc, hr⟩ := hB (by omega)
      rw [hr] at hi
      by_cases heq : startRow ℓ p m + v = ℓ
      · omega
      · have hw : width ℓ v q (startRow ℓ p m) = q + 2 := by
          unfold width; rw [if_neg (by omega), if_neg (by omega)]
        rw [hw] at hG
        rw [hc]; exact (interval_B hv hq β hβ hG (by omega) ho.le (fun i hi => ih' i hi)).2.1 i hi

/-- 第8.27節：区間 `m` とそれ以前で理想の検査が成り立てば、`m` の末尾の一つ前の列は零。 -/
theorem strip_penult {ℓ v q : ℕ} (hv : v < ℓ) (hq : 2 ≤ q) (β : Fin ℓ → K)
    (hβ : ∀ j, β j ≠ 0) (X : ℕ → Fin ℓ → K) (m : ℕ)
    (hcond : ∀ m', m' ≤ m → StripCond ℓ v q hv β X m') :
    X (penultCol ℓ v q m) = 0 := by
  classical
  have hℓ : 0 < ℓ := by omega
  set p := q * ℓ + v with hp
  have hY0 := strip_fwd hv hq β hβ X (m + 1) (fun m' hm' => hcond m' (by omega)) m (by omega)
  rw [← hp] at hY0
  obtain ⟨G, hG⟩ := hcond m le_rfl
  rw [← hp] at hG
  have ho : startRow ℓ p m < ℓ := Nat.mod_lt _ hℓ
  unfold penultCol
  rw [← hp]
  by_cases h0 : startRow ℓ p m + v = 0
  · have hw : width ℓ v q (startRow ℓ p m) = q := by unfold width; rw [if_pos h0]
    rw [hw] at hG ⊢
    have := interval_zero hv hq β hβ hG (q - 2) (by omega)
    simpa [show startCol ℓ p m + q - 2 = startCol ℓ p m + (q - 2) by omega] using this
  · by_cases hle : startRow ℓ p m + v ≤ ℓ
    · have hw : width ℓ v q (startRow ℓ p m) = q + 1 := by
        unfold width; rw [if_neg h0, if_pos hle]
      rw [hw] at hG ⊢
      have := (interval_A hv hq β hβ hG hle (fun i hi => hY0 i hi)).1 (q - 1) (by omega) (by omega)
      simpa [show startCol ℓ p m + (q + 1) - 2 = startCol ℓ p m + (q - 1) by omega] using this
    · have hw : width ℓ v q (startRow ℓ p m) = q + 2 := by
        unfold width; rw [if_neg h0, if_neg hle]
      rw [hw] at hG ⊢
      have := (interval_B hv hq β hβ hG (by omega) ho.le (fun i hi => hY0 i hi)).1 q hq le_rfl
      simpa [show startCol ℓ p m + (q + 2) - 2 = startCol ℓ p m + q by omega] using this

/-- **繰り越し版の区間定理。** -/
theorem strip_zero_carry {ℓ v q : ℕ} (hv : v < ℓ) (hq : 2 ≤ q) (β : Fin ℓ → K)
    (hβ : ∀ j, β j ≠ 0) (X : ℕ → Fin ℓ → K) (nI : ℕ)
    (hcond : ∀ m, m < nI → (∀ m', m' < m → X (penultCol ℓ v q m') = 0) →
      StripCond ℓ v q hv β X m)
    (hout : ∀ (c : ℕ) (i : Fin ℓ), nI * (q * ℓ + v) ≤ c * ℓ + i → X c i = 0) :
    ∀ c, X c = 0 := by
  have hall : ∀ m, m < nI → StripCond ℓ v q hv β X m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      exact hcond m hm (fun m' hm' =>
        strip_penult hv hq β hβ X m' (fun m'' hm'' => ih m'' (by omega) (by omega)))
  exact strip_zero hv hq β hβ X nI hall hout

/-- **評価の形の繰り越し版。** -/
theorem strip_zero_carry_of_eval {ℓ v q : ℕ} (hv : v < ℓ) (hq : 2 ≤ q) (β : Fin ℓ → K)
    (hβ : ∀ j, β j ≠ 0) {ι : Type*} [Fintype ι] (t : ι → K) (ht : Function.Injective t)
    (c : K) (hc : c ≠ 0) (hdet : (Jmat ℓ v q hv β).det = C c * ∏ i, (Polynomial.X - C (t i)))
    (ζ : ι → Fin ℓ → K)
    (hζ : ∀ i, ζ i ᵥ* ((Jmat ℓ v q hv β).map (eval (t i))) = 0)
    (hker : ∀ i (x : Fin ℓ → K), x ᵥ* ((Jmat ℓ v q hv β).map (eval (t i))) = 0 →
      ∃ a : K, x = a • ζ i)
    (X : ℕ → Fin ℓ → K) (nI : ℕ)
    (hcheck : ∀ m, m < nI → (∀ m', m' < m → X (penultCol ℓ v q m') = 0) →
      ∀ i, ζ i ⬝ᵥ (fun k => (Fpoly X (startCol ℓ (q * ℓ + v) m)
        (width ℓ v q (startRow ℓ (q * ℓ + v) m)) k).eval (t i)) = 0)
    (hout : ∀ (c : ℕ) (i : Fin ℓ), nI * (q * ℓ + v) ≤ c * ℓ + i → X c i = 0) :
    ∀ c, X c = 0 := by
  refine strip_zero_carry hv hq β hβ X nI (fun m hm hpen => ?_) hout
  obtain ⟨G, hG⟩ := (kernel_eval_iff_factor _ t ht c hc hdet ζ hζ hker _).mp (hcheck m hm hpen)
  refine ⟨G, fun i k => ?_⟩
  rw [← hG, Fpoly_coeff]

end RectangularH3.DuetU2
