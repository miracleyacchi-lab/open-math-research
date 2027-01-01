import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.Basic

/-!
# 置換の軌道に沿った一次漸化式（第6.12節の左核の計算の準備）

`x_i = c_i x_{π i}`（全ての `i`）を満たすベクトル `x` を、置換 `π` の軌道ごとに調べる。
`J(t) = I + S D(t)` の左核の方程式はこの形になる（`c_i = -β_i t^{e_i}`）。
-/

namespace RectangularH3.DuetU2

open Function Finset

variable {n : Type*} (π : Equiv.Perm n)

theorem iterate_orderOf [Finite n] (i : n) : π^[orderOf π] i = i := by
  rw [Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one]; rfl

theorem minimalPeriod_perm_pos [Finite n] (i : n) : 0 < minimalPeriod π i :=
  IsPeriodicPt.minimalPeriod_pos (orderOf_pos π) (iterate_orderOf π i)

/-- 同じ軌道の点は `π^[k] i`（`k < 周期`）と一意に書ける。 -/
theorem exists_iterate_lt [Finite n] (i j : n) (h : π.SameCycle i j) :
    ∃ k < minimalPeriod π i, π^[k] i = j := by
  obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
  refine ⟨k % minimalPeriod π i, Nat.mod_lt _ (minimalPeriod_perm_pos π i), ?_⟩
  rw [iterate_mod_minimalPeriod_eq, Equiv.Perm.iterate_eq_pow, hk]

theorem iterate_inj_lt (i : n) {k k' : ℕ} (hk : k < minimalPeriod π i)
    (hk' : k' < minimalPeriod π i) (h : π^[k] i = π^[k'] i) : k = k' :=
  (iterate_eq_iterate_iff_of_lt_minimalPeriod hk hk').mp h

theorem sameCycle_iterate (i : n) (k : ℕ) : π.SameCycle i (π^[k] i) :=
  ⟨k, by rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow]⟩

variable {K : Type*} [Field K]

/-- (K1) 漸化式を `k` 回たどる。 -/
theorem rec_iterate (c : n → K) (x : n → K) (hx : ∀ i, x i = c i * x (π i)) (i : n) (k : ℕ) :
    x i = (∏ m ∈ range k, c (π^[m] i)) * x (π^[k] i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ih, prod_range_succ, hx (π^[k] i), iterate_succ_apply']
    ring

/-- (K2) 零でない値をもつ軌道では、周期分の積は 1。 -/
theorem rec_prod_one (c : n → K) (x : n → K) (hx : ∀ i, x i = c i * x (π i)) (i : n)
    (hxi : x i ≠ 0) : ∏ m ∈ range (minimalPeriod π i), c (π^[m] i) = 1 := by
  have h := rec_iterate π c x hx i (minimalPeriod π i)
  rw [iterate_minimalPeriod] at h
  have : (∏ m ∈ range (minimalPeriod π i), c (π^[m] i)) * x i = 1 * x i := by
    rw [one_mul]; exact h.symm
  exact mul_right_cancel₀ hxi this

/-- (K3) 係数が全て零でなければ、一点の値で軌道上の値が決まる。 -/
theorem rec_iterate_eq (c : n → K) (hc : ∀ i, c i ≠ 0) (x : n → K)
    (hx : ∀ i, x i = c i * x (π i)) (i : n) (k : ℕ) :
    x (π^[k] i) = (∏ m ∈ range k, c (π^[m] i))⁻¹ * x i := by
  have h := rec_iterate π c x hx i k
  have hp : (∏ m ∈ range k, c (π^[m] i)) ≠ 0 := prod_ne_zero_iff.mpr (fun m _ => hc _)
  rw [h, ← mul_assoc, inv_mul_cancel₀ hp, one_mul]

theorem rec_zero_on_orbit [Finite n] (c : n → K) (hc : ∀ i, c i ≠ 0) (x : n → K)
    (hx : ∀ i, x i = c i * x (π i)) (i j : n) (hij : π.SameCycle i j) (hxi : x i = 0) :
    x j = 0 := by
  obtain ⟨k, -, rfl⟩ := exists_iterate_lt π i j hij
  rw [rec_iterate_eq π c hc x hx i k, hxi, mul_zero]

/-- (K4) 周期分の積が 1 なら、軌道上にだけ値をもつ解で `x r = 1` となるものがある。 -/
theorem rec_exists [Finite n] (c : n → K) (hc : ∀ i, c i ≠ 0) (r : n)
    (hprod : ∏ m ∈ range (minimalPeriod π r), c (π^[m] r) = 1) :
    ∃ x : n → K, (∀ i, x i = c i * x (π i)) ∧ x r = 1 ∧ (∀ j, ¬ π.SameCycle r j → x j = 0) := by
  classical
  set L := minimalPeriod π r with hL
  have hL0 : 0 < L := minimalPeriod_perm_pos π r
  -- 軌道上の点の番号
  let idx : n → ℕ := fun j =>
    if h : π.SameCycle r j then Classical.choose (exists_iterate_lt π r j h) else 0
  have hidx : ∀ j (h : π.SameCycle r j), idx j < L ∧ π^[idx j] r = j := by
    intro j h
    simp only [idx, dif_pos h]
    exact Classical.choose_spec (exists_iterate_lt π r j h)
  have hidx_eq : ∀ k, k < L → idx (π^[k] r) = k := by
    intro k hk
    have h := hidx _ (sameCycle_iterate π r k)
    exact iterate_inj_lt π r h.1 hk h.2
  let x : n → K := fun j =>
    if π.SameCycle r j then (∏ m ∈ range (idx j), c (π^[m] r))⁻¹ else 0
  refine ⟨x, fun i => ?_, ?_, fun j hj => by simp [x, hj]⟩
  · by_cases hi : π.SameCycle r i
    · have hpi : π.SameCycle r (π i) := hi.trans (Equiv.Perm.SameCycle.refl π i |>.apply_right)
      obtain ⟨hk, hki⟩ := hidx i hi
      set k := idx i with hkdef
      have hπi : π i = π^[k + 1] r := by rw [iterate_succ_apply', hki]
      simp only [x, if_pos hi, if_pos hpi]
      by_cases hk1 : k + 1 < L
      · have e2 : idx (π i) = k + 1 := by rw [hπi]; exact hidx_eq _ hk1
        rw [e2, prod_range_succ, hki, mul_inv]
        have hci : c i ≠ 0 := hc i
        rw [mul_comm ((∏ m ∈ range k, c (π^[m] r))⁻¹), ← mul_assoc, mul_inv_cancel₀ hci, one_mul]
      · have hkL : k + 1 = L := by omega
        have hπr : π i = r := by rw [hπi, hkL, iterate_minimalPeriod]
        rw [hπr]
        have hr : idx r = 0 := by
          have := hidx_eq 0 hL0; simpa using this
        rw [hr, prod_range_zero, inv_one, mul_one]
        rw [← hkL, prod_range_succ, hki] at hprod
        exact inv_eq_of_mul_eq_one_right hprod
    · have hpi : ¬ π.SameCycle r (π i) := fun h => hi (h.trans
        ((Equiv.Perm.SameCycle.refl π i).apply_right).symm)
      simp [x, hi, hpi]
  · have hr : idx r = 0 := by have := hidx_eq 0 hL0; simpa using this
    simp [x, hr, Equiv.Perm.SameCycle.refl]

end RectangularH3.DuetU2
