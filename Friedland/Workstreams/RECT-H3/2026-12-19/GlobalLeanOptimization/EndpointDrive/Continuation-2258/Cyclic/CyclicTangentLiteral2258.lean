import ProjectedTangent
import Mathlib.Tactic.FieldSimp

namespace RectangularH3.G29OneTarget

open Matrix

variable {a b c r : ℕ}
variable (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)

def pureCyclic2258 (X : Fin a → ℂ) (Y : Fin b → ℂ) (Z : Fin c → ℂ) :
    TensorIndex a b c → ℂ := fun p => X p.1 * Y p.2.1 * Z p.2.2

theorem tangent_column_mem2258 (q : ArmIndex a b c r) :
    (fun p => tangentMatrix x y z p q) ∈ LinearMap.range (tangentMatrix x y z).mulVecLin := by
  refine ⟨Pi.single q 1, ?_⟩
  change (tangentMatrix x y z).mulVec (Pi.single q 1) = _
  exact Matrix.mulVec_single_one _ _

theorem third_arm_mem2258 (j u : Fin r) :
    pureCyclic2258 (x j) (y j) (z u) ∈
      LinearMap.range (tangentMatrix x y z).mulVecLin := by
  classical
  have hh (s : Fin c) := (LinearMap.range (tangentMatrix x y z).mulVecLin).smul_mem
    (z u s) (tangent_column_mem2258 x y z (j, .inr (.inr s)))
  have hs := (LinearMap.range (tangentMatrix x y z).mulVecLin).sum_mem
    (fun s (_ : s ∈ (Finset.univ : Finset (Fin c))) => hh s)
  convert hs using 1
  ext ⟨i,l,k⟩
  simp [pureCyclic2258, tangentMatrix, Pi.smul_apply, smul_eq_mul, mul_ite, mul_comm, mul_left_comm]

theorem second_arm_mem2258 (j u : Fin r) :
    pureCyclic2258 (x u) (y j) (z u) ∈
      LinearMap.range (tangentMatrix x y z).mulVecLin := by
  classical
  have hh (s : Fin b) := (LinearMap.range (tangentMatrix x y z).mulVecLin).smul_mem
    (y j s) (tangent_column_mem2258 x y z (u, .inr (.inl s)))
  have hs := (LinearMap.range (tangentMatrix x y z).mulVecLin).sum_mem
    (fun s (_ : s ∈ (Finset.univ : Finset (Fin b))) => hh s)
  convert hs using 1
  ext ⟨i,l,k⟩
  simp [pureCyclic2258, tangentMatrix, Pi.smul_apply, smul_eq_mul, mul_ite, mul_comm, mul_left_comm]

theorem first_arm_mem2258 (u : Fin r) (X : Fin a → ℂ) :
    pureCyclic2258 X (y u) (z u) ∈ LinearMap.range (tangentMatrix x y z).mulVecLin := by
  classical
  have hh (s : Fin a) := (LinearMap.range (tangentMatrix x y z).mulVecLin).smul_mem
    (X s) (tangent_column_mem2258 x y z (u, .inl s))
  have hs := (LinearMap.range (tangentMatrix x y z).mulVecLin).sum_mem
    (fun s (_ : s ∈ (Finset.univ : Finset (Fin a))) => hh s)
  convert hs using 1
  ext ⟨i,l,k⟩
  simp [pureCyclic2258, tangentMatrix, Pi.smul_apply, smul_eq_mul, mul_ite, mul_assoc]

/-- The normalized off-diagonal column in (54), directly in the range of the original
tangent and with both of its original point labels. The diagonal uses `first_arm_mem2258`. -/
theorem native_secant_col_mem2258
    (j u : Fin r) (base next vj vu : Fin a → ℂ) (δ θ sj su : ℂ)
    (hδ : δ ≠ 0) (hs : sj - su ≠ 0)
    (hj : ∀ h, x j h = base h + δ * (sj * next h + θ * vj h))
    (hu : ∀ h, x u h = base h + δ * (su * next h + θ * vu h)) :
    pureCyclic2258 (fun h => next h + θ * ((vj h - vu h) / (sj - su))) (y j) (z u) ∈
      LinearMap.range (tangentMatrix x y z).mulVecLin := by
  let S := LinearMap.range (tangentMatrix x y z).mulVecLin
  have h := S.smul_mem (δ * (sj - su))⁻¹
    (S.sub_mem (third_arm_mem2258 x y z j u) (second_arm_mem2258 x y z j u))
  convert h using 1
  ext ⟨i,l,k⟩
  simp only [pureCyclic2258, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hj, hu]
  field_simp
  ring

#print axioms native_secant_col_mem2258
#print axioms first_arm_mem2258

end RectangularH3.G29OneTarget
