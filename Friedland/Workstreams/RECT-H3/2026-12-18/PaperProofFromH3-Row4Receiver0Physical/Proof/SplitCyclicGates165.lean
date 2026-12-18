import SplitProjectedGate160
import SplitGateProduct160
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace RectangularH3.SmallWide.Split165
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split159
noncomputable section

variable {r b s n : ℕ}

/-- A selected square minor controls the actual incoming rows. -/
theorem incoming_of_selected (A : Matrix (Fin n) (Fin (b-s)) ℂ)
    (pick : Fin (b-s) ↪ Fin n) (h : (A.submatrix pick id).det≠0) :
    Function.Surjective (fun x : Fin n → ℂ => vecMul x A) := by
  classical
  intro v
  have hs : Function.Surjective (fun x : Fin (b-s) → ℂ => vecMul x (A.submatrix pick id)) :=
    Matrix.vecMul_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr h.isUnit)
  obtain ⟨x,hx⟩ := hs v
  let u : Fin n → ℂ := ∑ j, x j • Pi.single (pick j) (1:ℂ)
  refine ⟨u,?_⟩
  rw [← hx]
  funext i
  change (Matrix.vecMulLinear A) u i = _
  simp only [u,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  change ∑ j, x j * vecMul (Pi.single (pick j) 1) A i = _
  simp only [Matrix.single_one_vecMul]
  rfl

/-- Apply the exact projected gate to a selected subset of actual marks.
Evaluating it certifies the whole incoming matrix without a rank replay. -/
theorem incoming_literal_of_gate
    (E : Fin s ⊕ Fin (b-s) ≃ Fin b)
    (own : Fin s ↪ Fin r) (inc : Fin n ↪ Fin r) (pick : Fin (b-s) ↪ Fin n)
    (p : RawVar r b → ℂ)
    (hp : eval p (markRows (b:=b) (pick.trans inc) * polyHead (b:=b) E (markRows own)).det ≠ 0) :
    Function.Surjective (fun x : Fin n → ℂ => vecMul x
      (((markRows (b:=b) inc).map (eval p)) * ((polyHead (b:=b) E (markRows own)).map (eval p)))) := by
  have he : ((markRows (b:=b) (pick.trans inc) * polyHead (b:=b) E (markRows own)).map (eval p)) =
      (((markRows (b:=b) inc).map (eval p)) * ((polyHead (b:=b) E (markRows own)).map (eval p))).submatrix pick id := by
    rw [Matrix.map_mul]
    rfl
  rw [RingHom.map_det,RingHom.mapMatrix_apply,he] at hp
  exact incoming_of_selected _ pick hp

#print axioms incoming_literal_of_gate
end
end RectangularH3.SmallWide.Split165
