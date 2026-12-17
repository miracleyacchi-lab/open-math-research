import EarlyPureReceiverChart97

/-! Saturate an actual single receiving block after the coordinate
specialization of its third-axis evaluation factors. -/
namespace RectangularH3.EarlyTransport46
open Matrix
open scoped BigOperators
variable {r b s k f e : ℕ}

def pureSlottedProducts98 (Y : Matrix (Fin r) (Fin k) ℂ)
    (list : Fin e → Fin k ↪ Fin r) : Matrix (Fin e × Fin k) (Fin e × Fin k) ℂ :=
  fun a p => if p.1 = a.1 then Y (list a.1 a.2) p.2 else 0

/-- One joined receiving minor for the actual specialized products.
The same projected middle-label matrix is used throughout every slot. -/
theorem pure_slotted_products_full98
    (Y : Matrix (Fin r) (Fin k) ℂ) (list : Fin e → Fin k ↪ Fin r)
    (hY : ∀ z, IsUnit (Y.submatrix (list z) id)) :
    Function.Surjective (fun u => vecMul u (pureSlottedProducts98 Y list)) := by
  classical
  intro v
  choose u hu using fun z : Fin e =>
    (Matrix.vecMul_surjective_iff_isUnit.mpr (hY z)) (fun j => v (z,j))
  refine ⟨fun x => u x.1 x.2,funext fun x => ?_⟩
  rcases x with ⟨z,j⟩
  simp only [vecMul_apply_eq_sum,Fintype.sum_prod_type,pureSlottedProducts98,mul_ite,mul_zero]
  rw [Finset.sum_eq_single z]
  · simpa only [if_pos rfl,if_true,vecMul_apply_eq_sum,Matrix.submatrix_apply,id_eq] using congrFun (hu z) j
  · intro a _ ha
    have hb : z ≠ a := Ne.symm ha
    simp [hb]
  · simp

#print axioms pure_slotted_products_full98
end RectangularH3.EarlyTransport46
