import Target
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Matrix.Block
namespace RectangularH3.Four.V24
open scoped BigOperators Matrix
noncomputable section

/-- V24 §6.8, k<b. The native pencil on the first k+1 coordinates. -/
def basePencil1225 (b k : ℕ) (t : ℂ) : Matrix (Fin k) (Fin b) ℂ := fun i j=>
  (if j.val=i.val+1 then 1 else 0)-t*(if j.val=i.val then 1 else 0)

def basePencilPivot1225 {b k : ℕ} (h : k+1≤b) : Fin k↪Fin b where
  toFun i:=⟨i.val+1,by omega⟩
  inj' := by
    intro i j hij
    have hh : i.val+1=j.val+1 := congrArg Fin.val hij
    exact Fin.ext (by omega)

def corePower1225 (b k : ℕ) (t : ℂ) : Fin b→ℂ := fun j=>if j.val≤k then t^j.val else 0

/-- Every literal power mark is in the specialized pencil kernel; the
same k pivot columns have determinant one at every slope. -/
theorem base_pencil_power_kernel1225 {b k : ℕ} (h : k+1≤b) (t : ℂ) :
    basePencil1225 b k t *ᵥ corePower1225 b k t = 0 := by
  funext i
  change (∑ j : Fin b, basePencil1225 b k t i j *corePower1225 b k t j)=0
  simp only [basePencil1225,sub_mul,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum]
  let j0 : Fin b:=⟨i.val,by omega⟩
  let j1 : Fin b:=⟨i.val+1,by omega⟩
  have hsum (j0 : Fin b) : (∑ j : Fin b,(if j.val=j0.val then (1:ℂ) else 0)*corePower1225 b k t j)
      =corePower1225 b k t j0 := by
    classical
    rw [Finset.sum_eq_single j0]
    · simp
    · intro j _ hj
      rw [if_neg (fun hh=>hj (Fin.ext hh)),zero_mul]
    · simp
  rw [show i.val+1=j1.val by rfl,hsum,show i.val=j0.val by rfl,hsum]
  simp only [corePower1225,j1,j0,if_pos (by omega : i.val+1≤k),
    if_pos (by omega : i.val≤k),pow_succ]
  ring

theorem base_pencil_extra_kernel1225 {b k : ℕ} (t : ℂ) (j : Fin b) (hj : k<j.val) :
    basePencil1225 b k t *ᵥ (fun p=>if p=j then (1:ℂ) else 0)=0 := by
  funext i
  change (∑ p : Fin b,basePencil1225 b k t i p*(if p=j then (1:ℂ) else 0))=0
  classical
  rw [Finset.sum_eq_single j]
  · simp [basePencil1225,if_neg (by omega : j.val≠i.val+1),
      if_neg (by omega : j.val≠i.val)]
  · intro p _ hp
    rw [if_neg hp,mul_zero]
  · simp

theorem base_pencil_pivot_det1225 {b k : ℕ} (h : k+1≤b) (t : ℂ) :
    ((basePencil1225 b k t).submatrix id (basePencilPivot1225 h)).det=1 := by
  let A := (basePencil1225 b k t).submatrix id (basePencilPivot1225 h)
  have hA : A.IsLowerTriangular := by
    intro i j hij
    have hh : i.val<j.val := hij
    change ((if j.val+1=i.val+1 then (1:ℂ) else 0)-t*(if j.val+1=i.val then 1 else 0))=0
    rw [if_neg (by omega : j.val+1≠i.val+1),if_neg (by omega : j.val+1≠i.val),mul_zero,sub_zero]
  rw [show ((basePencil1225 b k t).submatrix id (basePencilPivot1225 h)).det=A.det by rfl,
    Matrix.det_of_isLowerTriangular A hA]
  apply Finset.prod_eq_one
  intro i _
  change ((if i.val+1=i.val+1 then (1:ℂ) else 0)-t*(if i.val+1=i.val then 1 else 0))=1
  simp

#print axioms base_pencil_power_kernel1225
#print axioms base_pencil_extra_kernel1225
#print axioms base_pencil_pivot_det1225
end
end RectangularH3.Four.V24
