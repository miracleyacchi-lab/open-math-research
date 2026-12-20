import SixOnePivotChart140
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.LinearCombination

namespace RectangularH3.FirstAxes.SixOne
open Matrix
open scoped BigOperators Matrix
noncomputable section

def commonFirstU {J : Type*} {k l : ℕ} (H : Matrix (Fin k ⊕ Fin l) J ℂ)
    (j : J) (a : Fin (k+1)) : ℂ := Fin.cases 1 (fun i => H (.inl i) j) a

def commonFirstV {J : Type*} {k l : ℕ} (H : Matrix (Fin k ⊕ Fin l) J ℂ)
    (j : J) (a : Fin (l+1)) : ℂ := Fin.cases 1 (fun i => H (.inr i) j) a

def commonFirstDeleted {n k l : ℕ}
    (H : Matrix (Fin k ⊕ Fin l) (Fin (n+1)) ℂ) (j : Fin (n+1)) :
    Matrix (Fin k ⊕ Fin l) (Fin n) ℂ := Matrix.of fun r i =>
      r.elim (fun a => linePivot (commonFirstU H j) (commonFirstU H (j.succAbove i)) a)
        (fun b => linePivot (commonFirstV H j) (commonFirstV H (j.succAbove i)) b)

theorem commonFirstDeleted_entry {n k l : ℕ}
    (H : Matrix (Fin k ⊕ Fin l) (Fin (n+1)) ℂ) (j : Fin (n+1)) (r i) :
    commonFirstDeleted H j r i = H r (j.succAbove i) - H r j := by
  cases r <;> simp [commonFirstDeleted,linePivot,commonFirstU,commonFirstV]

/-- Restore the deleted coefficient by the sum-zero equation. The first
coordinate of both receiver projections is precisely the sum. -/
def commonFirstRestore {n : ℕ} (j : Fin (n+1)) (x : Fin n → ℂ) :
    Fin (n+1) → ℂ := j.succAboveCases (-∑ i,x i) x

theorem commonFirstRestore_sum {n : ℕ} (j : Fin (n+1)) (x : Fin n → ℂ) :
    ∑ h, commonFirstRestore j x h = 0 := by
  rw [Fin.sum_univ_succAbove _ j]
  simp [commonFirstRestore]

theorem commonFirstRestore_restrict {n : ℕ} (j : Fin (n+1))
    (y : Fin (n+1) → ℂ) (hy : ∑ i,y i = 0) :
    commonFirstRestore j (y ∘ j.succAbove) = y := by
  funext i
  refine Fin.succAboveCases j ?_ (fun a => ?_) i
  · have h := hy
    rw [Fin.sum_univ_succAbove _ j] at h
    simp only [commonFirstRestore,Fin.succAbove_cases_eq_insertNth, Fin.insertNth_apply_same,Function.comp_apply]
    linear_combination -h
  · simp [commonFirstRestore]

theorem commonFirstDeleted_mulVec {n k l : ℕ}
    (H : Matrix (Fin k ⊕ Fin l) (Fin (n+1)) ℂ) (j : Fin (n+1))
    (x : Fin n → ℂ) :
    (commonFirstDeleted H j).mulVec x = H.mulVec (commonFirstRestore j x) := by
  funext r
  simp only [Matrix.mulVec,dotProduct,commonFirstDeleted_entry,sub_mul,Finset.sum_sub_distrib]
  rw [Fin.sum_univ_succAbove _ j]
  simp [commonFirstRestore,Finset.mul_sum,sub_eq_add_neg,add_comm]

/-- The two apparent line scalars coincide before removing the evaluation
label; its first coordinate is 1 on both sides. -/
theorem commonFirst_line_scalars {n k l : ℕ}
    (H : Matrix (Fin k ⊕ Fin l) (Fin (n+1)) ℂ) (j : Fin (n+1))
    (w : Fin (n+1) → ℂ) {α β : ℂ}
    (hU : linearTarget (commonFirstU H) id w = α • commonFirstU H j)
    (hV : linearTarget (commonFirstV H) id w = β • commonFirstV H j) :
    α = β := by
  have hu := congrFun hU 0
  have hv := congrFun hV 0
  simp [linearTarget, commonFirstU, Pi.smul_apply, smul_eq_mul] at hu
  simp [linearTarget, commonFirstV, Pi.smul_apply, smul_eq_mul] at hv
  exact hu.symm.trans hv

/-- One specialization of both full projections works at every omitted j. -/
theorem commonFirst_deleted_surj {n k l : ℕ}
    (H : Matrix (Fin k ⊕ Fin l) (Fin (n+1)) ℂ)
    (hlift : ∀ u, ∃ y, (∑ i,y i)=0 ∧ H.mulVec y=u)
    (j : Fin (n+1)) : Function.Surjective (commonFirstDeleted H j).mulVec := by
  intro u
  obtain ⟨y,hy,hHy⟩ := hlift u
  exact ⟨y ∘ j.succAbove, by rw [commonFirstDeleted_mulVec,commonFirstRestore_restrict _ _ hy,hHy]⟩

theorem commonFirst_deleted_kernel {n k l : ℕ}
    (H : Matrix (Fin k ⊕ Fin l) (Fin (n+1)) ℂ)
    (W : Fin (n+1) → ℂ) (hWsum : ∑ i,W i=0)
    (hker : ∀ y, (∑ i,y i)=0 → (H.mulVec y=0 ↔ ∃ α : ℂ,y=α • W))
    (j : Fin (n+1)) (x : Fin n → ℂ) :
    (commonFirstDeleted H j).mulVec x=0 ↔ ∃ α : ℂ,x=α • (W ∘ j.succAbove) := by
  rw [commonFirstDeleted_mulVec,hker _ (commonFirstRestore_sum j x)]
  constructor
  · rintro ⟨α,h⟩
    refine ⟨α,funext fun i => ?_⟩
    simpa [commonFirstRestore] using congrFun h (j.succAbove i)
  · rintro ⟨α,rfl⟩
    refine ⟨α,?_⟩
    have hh : (∑ i,(α • W) i)=0 := by
      simp [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,hWsum]
    exact commonFirstRestore_restrict j (α • W) hh

theorem commonFirst_deleted_nonzero {n : ℕ}
    (W : Fin (n+1) → ℂ) (hWsum : ∑ i,W i=0) (hW : W≠0)
    (j : Fin (n+1)) : (W ∘ j.succAbove)≠0 := by
  intro h
  apply hW
  rw [← commonFirstRestore_restrict j W hWsum,h]
  funext i
  refine Fin.succAboveCases j ?_ (fun a => ?_) i <;> simp [commonFirstRestore]

end
end RectangularH3.FirstAxes.SixOne
