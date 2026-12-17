import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Ring

/-! SECOND_GAP §1: exact polynomial normalization of one plain-packet
kernel row, retaining its actual selected product at zero. -/
namespace RectangularH3.EarlyTransport46
open scoped BigOperators
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Zero-based packet indices. Multiplication by a single common power
clears all negative exponents in the divided differences. -/
theorem ladder_divdiff97 {p : ℕ} (τ : K) (j h : Fin p)
    (hne : τ^(p-1-j.val) ≠ τ^(p-1-h.val)) :
    τ^(p-1) * ((τ^j.val - τ^h.val) / (τ^(p-1-j.val) - τ^(p-1-h.val))) =
      -(τ^(j.val+h.val)) := by
  rw [← mul_div_assoc]
  apply (div_eq_iff (sub_ne_zero.mpr hne)).mpr
  have HJ : τ^(j.val+h.val) * τ^(p-1-j.val) = τ^(p-1) * τ^h.val := by
    rw [← pow_add,← pow_add]
    congr 1
    omega
  have HH : τ^(j.val+h.val) * τ^(p-1-h.val) = τ^(p-1) * τ^j.val := by
    rw [← pow_add,← pow_add]
    congr 1
    omega
  rw [mul_sub,neg_mul,mul_sub,HJ,HH,neg_sub]

/-- The polynomial normalized row: all coordinates below the selected one
vanish in the kernel basis vector, and that coordinate is one. Terms above
it carry strictly positive powers. -/
def ladderNormalized97 {p : ℕ} (h j₀ : Fin p) (α : Fin p → K)
    (u : Fin p → V) (τ : K) : V :=
  ∑ j ∈ Finset.univ.erase h, (α j * τ^(j.val-j₀.val)) • u j

theorem ladder_normalized_at_zero97 {p : ℕ} (h j₀ : Fin p) (α : Fin p → K)
    (u : Fin p → V) (h₀ : j₀ ≠ h) (hα : α j₀ = 1)
    (hbefore : ∀ j : Fin p, j ≠ h → j.val < j₀.val → α j = 0) :
    ladderNormalized97 h j₀ α u 0 = u j₀ := by
  unfold ladderNormalized97
  rw [Finset.sum_eq_single j₀]
  · simp [hα]
  · intro j hj hneq
    have hne := (Finset.mem_erase.mp hj).1
    rcases lt_or_ge j.val j₀.val with hlt|hge
    · simp [hbefore j hne hlt]
    · have hlt : j₀.val < j.val := by
        have hd : j.val ≠ j₀.val := fun eq => hneq (Fin.ext eq)
        omega
      simp [zero_pow (by omega : j.val-j₀.val ≠ 0)]
  · intro h
    exact False.elim (h (Finset.mem_erase.mpr ⟨h₀,Finset.mem_univ _⟩))

/-- At nonzero parameters the polynomial expression is the actual
divided-difference row multiplied by a scalar; no formal row replacement. -/
theorem ladder_normalized_actual97 {p : ℕ} (h j₀ : Fin p) (α : Fin p → K)
    (u : Fin p → V) (τ : K)
    (hne : ∀ j : Fin p, j ≠ h → τ^(p-1-j.val) ≠ τ^(p-1-h.val))
    (hbefore : ∀ j : Fin p, j ≠ h → j.val < j₀.val → α j = 0) :
    τ^(j₀.val+h.val) • ladderNormalized97 h j₀ α u τ =
      -τ^(p-1) • (∑ j ∈ Finset.univ.erase h,
        (α j * ((τ^j.val-τ^h.val)/(τ^(p-1-j.val)-τ^(p-1-h.val)))) • u j) := by
  simp only [ladderNormalized97,Finset.smul_sum,smul_smul]
  apply Finset.sum_congr rfl
  intro j hj
  have hjh := (Finset.mem_erase.mp hj).1
  rcases lt_or_ge j.val j₀.val with hl|hl
  · simp [hbefore j hjh hl]
  · congr 1
    calc
      _ = α j * τ^(j.val+h.val) := by
        rw [mul_left_comm, ← pow_add]
        congr 2
        omega
      _ = α j * -(τ^(p-1) * ((τ^j.val-τ^h.val)/(τ^(p-1-j.val)-τ^(p-1-h.val)))) := by
        rw [ladder_divdiff97 τ j h (hne j hjh),neg_neg]
      _ = _ := by ring

#print axioms ladder_normalized_at_zero97
#print axioms ladder_normalized_actual97
end RectangularH3.EarlyTransport46
