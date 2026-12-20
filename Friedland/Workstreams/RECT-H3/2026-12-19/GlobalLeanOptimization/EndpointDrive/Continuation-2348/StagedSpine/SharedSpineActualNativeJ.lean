import SharedSpineActualPureRadical
import SharedSpineActualRawNormalTensor

open scoped TensorProduct
namespace RectangularH3.SharedSpine.Literal
open Matrix Module LinearMap

theorem actualRawJ_image_le_quotient_support {a b c r : ℕ}
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (N : RawIndex a b c → ℂ)
    (T : Dual ℂ ((Fin c → ℂ) ⊗[ℂ] (Pair a b ⧸ radialSpan x y)))
    (hT : ∀ e v, (TensorProduct.curry T) e ((radialSpan x y).mkQ v) = rawNormal N e v)
    (s : Fin r) (U : Submodule ℂ (Vel a b)) :
    (actualRawJ (x s) (y s) (z s) (rawNormal N) U).map
        (((radialSpan x y).mkQ.comp (pairDLinear (x s) (y s))).comp U.subtype) ≤
      (LinearMap.range (TensorProduct.curry T)).dualCoannihilator := by
  rintro _ ⟨ρ,hρ,rfl⟩
  apply (Submodule.mem_dualCoannihilator _).mpr
  rintro _ ⟨e,rfl⟩
  have hB : (U.subtype.dualMap.comp (rawThirdEval (x s) (y s) (rawNormal N))).flip ρ = 0 :=
    hρ.1
  have he := DFunLike.congr_fun hB e
  change rawNormal N e (pairD (x s) ρ.val.1 (y s) ρ.val.2) = 0 at he
  change (TensorProduct.curry T) e ((radialSpan x y).mkQ
    (pairD (x s) ρ.val.1 (y s) ρ.val.2)) = 0
  rw [hT,he]

/-- Native S-valued J is the actual raw Hessian radical, not an
independently specified family. Its image in the ambient quotient is
exactly the literal pair derivative of that same raw radical. -/
theorem actual_native_contact_J_readback {a b c r : ℕ}
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (N : RawIndex a b c → ℂ)
    (T : Dual ℂ ((Fin c → ℂ) ⊗[ℂ] (Pair a b ⧸ radialSpan x y)))
    (hT : ∀ e v, (TensorProduct.curry T) e ((radialSpan x y).mkQ v) = rawNormal N e v)
    (s : Fin r) (U : Submodule ℂ (Vel a b)) :
    let S := (LinearMap.range (TensorProduct.curry T)).dualCoannihilator
    let D := ((radialSpan x y).mkQ.comp (pairDLinear (x s) (y s))).comp U.subtype
    let A := (actualRawJ (x s) (y s) (z s) (rawNormal N) U).map D
    ∃ J : Submodule ℂ S, J.map S.subtype = A ∧ A ≤ LinearMap.range D := by
  dsimp only
  let S := (LinearMap.range (TensorProduct.curry T)).dualCoannihilator
  let D := ((radialSpan x y).mkQ.comp (pairDLinear (x s) (y s))).comp U.subtype
  let A := (actualRawJ (x s) (y s) (z s) (rawNormal N) U).map D
  refine ⟨A.comap S.subtype,?_,?_⟩
  · apply Submodule.map_comap_eq_self
    simpa only [Submodule.range_subtype] using
      actualRawJ_image_le_quotient_support x y z N T hT s U
  · rintro _ ⟨w,_,rfl⟩
    exact ⟨w,rfl⟩

#print axioms actual_native_contact_J_readback
end RectangularH3.SharedSpine.Literal
