import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open scoped BigOperators
open Polynomial
namespace SixOneEta
noncomputable section

def den (same : Bool) (dc du : ℂ) : Polynomial ℂ :=
  if same then C du else C dc + X * C du

def num (same : Bool) (dv : ℂ) : Polynomial ℂ :=
  if same then C dv else X * C dv

theorem raw_slope_readback (same : Bool) (dc du dv η : ℂ)
    (hη : η ≠ 0) (hc : same = true → dc = 0)
    (hd : (den same dc du).eval η ≠ 0) :
    (num same dv).eval η / (den same dc du).eval η =
      (η * dv) / (dc + η * du) := by
  cases same
  · simp only [num, den, Bool.false_eq_true, if_false, eval_mul, eval_add, eval_X, eval_C]
  · have hc' := hc rfl
    subst dc
    have hu : du ≠ 0 := by simpa [den] using hd
    simp only [num, den, if_true, eval_C, zero_add]
    field_simp

theorem zero_slope_readback (same : Bool) (dc du dv : ℂ) :
    (num same dv).eval 0 / (den same dc du).eval 0 =
      if same then dv/du else 0 := by
  cases same <;> simp [num,den]

variable {L : Type*} [Fintype L] [DecidableEq L]

def guard (d : L → Polynomial ℂ) : Polynomial ℂ := ∏ h, d h

def clear (d n : L → Polynomial ℂ) (h : L) : Polynomial ℂ :=
  (∏ k ∈ Finset.univ.erase h, d k) * n h

omit [DecidableEq L] in
theorem guard_eval_ne (d : L → Polynomial ℂ) (η : ℂ)
    (hd : ∀ h, (d h).eval η ≠ 0) :
    (guard d).eval η ≠ 0 := by
  simpa only [guard,eval_prod] using
    (Finset.prod_ne_zero_iff.mpr fun h _ => hd h)

theorem clear_eval (d n : L → Polynomial ℂ) (η : ℂ) (h : L)
    (hd : (d h).eval η ≠ 0) :
    (clear d n h).eval η = (guard d).eval η * ((n h).eval η / (d h).eval η) := by
  have hf : (∏ k ∈ Finset.univ.erase h, d k) * d h = guard d := by
    exact Finset.prod_erase_mul Finset.univ d (Finset.mem_univ h)
  rw [← hf, eval_mul, clear, eval_mul]
  field_simp

theorem clear_sum_eval (d n : L → Polynomial ℂ) (η : ℂ) (a : L → ℂ)
    (hd : ∀ h, (d h).eval η ≠ 0) :
    (∑ h, C (a h) * clear d n h).eval η =
    (guard d).eval η * (∑ h, a h * ((n h).eval η / (d h).eval η)) := by
  rw [eval_finsetSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  rw [eval_mul, eval_C, clear_eval d n η h (hd h)]
  ring

theorem clear_affine_entry_eval (d n : L → Polynomial ℂ) (η : ℂ)
    (o : ℂ) (a : L → ℂ) (hd : ∀ h, (d h).eval η ≠ 0) :
    (guard d * C o + ∑ h, C (a h) * clear d n h).eval η =
      (guard d).eval η * (o + ∑ h, a h * ((n h).eval η / (d h).eval η)) := by
  rw [eval_add, eval_mul, eval_C, clear_sum_eval _ _ _ _ hd, mul_add]

theorem cluster_entry_raw_eval (same : L → Bool) (dc du dv a : L → ℂ)
    (o η : ℂ) (hη : η ≠ 0) (hc : ∀ h, same h = true → dc h = 0)
    (hd : ∀ h, (den (same h) (dc h) (du h)).eval η ≠ 0) :
    let d := fun h => den (same h) (dc h) (du h)
    let n := fun h => num (same h) (dv h)
    (guard d * C o + ∑ h, C (a h) * clear d n h).eval η =
      (guard d).eval η * (o + ∑ h, a h * ((η * dv h) / (dc h + η * du h))) := by
  dsimp only
  rw [clear_affine_entry_eval _ _ _ _ _ hd]
  congr 2
  apply Finset.sum_congr rfl
  intro h _
  rw [raw_slope_readback _ _ _ _ η hη (hc h) (hd h)]

theorem cluster_entry_zero_eval (same : L → Bool) (dc du dv a : L → ℂ)
    (o : ℂ) (hd : ∀ h, (den (same h) (dc h) (du h)).eval 0 ≠ 0) :
    let d := fun h => den (same h) (dc h) (du h)
    let n := fun h => num (same h) (dv h)
    (guard d * C o + ∑ h, C (a h) * clear d n h).eval 0 =
      (guard d).eval 0 * (o + ∑ h, a h * (if same h then dv h / du h else 0)) := by
  dsimp only
  rw [clear_affine_entry_eval _ _ _ _ _ hd]
  congr 2
  apply Finset.sum_congr rfl
  intro h _
  rw [zero_slope_readback]

end
end SixOneEta
#print axioms SixOneEta.cluster_entry_raw_eval
#print axioms SixOneEta.cluster_entry_zero_eval
