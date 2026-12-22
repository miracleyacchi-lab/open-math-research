import X2NormalizedQuotient0203
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Complex.Basic
namespace RectangularH3.X2
open Module

theorem x2_short_receiver_fixed_split0258 {b n : ℕ} {F I : Type*} [Fintype F] [Fintype I]
    (SY : (Fin b→ℂ) ≃ₗ[ℂ] (F→ℂ) × (I→ℂ))
    (hlo : Fintype.card I≤n) (hhi : n≤b) :
    ∃ (Ui Ug : Submodule ℂ (Fin b→ℂ))
      (P : (Fin b→ℂ) →ₗ[ℂ] (I→ℂ)) (Jref : (F→ℂ) →ₗ[ℂ] (Fin b→ℂ)),
      P.ker=Ug ∧ Function.Surjective (P.comp Ui.subtype) ∧
      finrank ℂ Ui=n ∧ finrank ℂ Ug=Fintype.card F ∧
      Jref.range=Ug ∧ Function.Bijective (frameTop0203 SY Jref) := by
  classical
  let A := F→ℂ
  let Z := I→ℂ
  let Jref : A→ₗ[ℂ](Fin b→ℂ) := SY.symm.toLinearMap.comp (LinearMap.inl ℂ A Z)
  let P : (Fin b→ℂ)→ₗ[ℂ]Z := (LinearMap.snd ℂ A Z).comp SY.toLinearMap
  have hDim := SY.finrank_eq
  simp only [Module.finrank_prod,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hDim
  have hN : n-Fintype.card I≤finrank ℂ A := by
    dsimp [A]
    rw [Module.finrank_fintype_fun_eq_card]
    omega
  obtain ⟨w, hw⟩ := exists_linearIndependent_of_le_finrank hN
  let L := Fintype.linearCombination ℂ w
  let U := SY.symm.toLinearMap.comp (L.prodMap (LinearMap.id : Z→ₗ[ℂ]Z))
  have hU : Function.Injective U := by
    intro x y h
    have hh := SY.symm.injective h
    change (L x.1,x.2)=(L y.1,y.2) at hh
    have h₁ : L x.1=L y.1 := congrArg (fun a : A × Z=>a.1) hh
    have h₂ : x.2=y.2 := congrArg (fun a : A × Z=>a.2) hh
    exact Prod.ext (hw.fintypeLinearCombination_injective h₁) h₂
  have hJ : Function.Injective Jref := by
    intro x y h
    have hh := SY.symm.injective h
    change (x,(0:Z))=(y,0) at hh
    exact congrArg Prod.fst hh
  refine ⟨U.range,Jref.range,P,Jref,?_,?_,?_,?_,rfl,?_⟩
  · ext x
    rw [LinearMap.mem_ker,LinearMap.mem_range]
    change (SY x).2=0 ↔ ∃ z, SY.symm (z,0)=x
    constructor
    · intro h
      exact ⟨(SY x).1,by rw [← h]; exact SY.symm_apply_apply x⟩
    · rintro ⟨z,rfl⟩
      exact congrArg Prod.snd (SY.apply_symm_apply (z,0))
  · intro z
    refine ⟨⟨SY.symm (0,z),⟨(0,z),?_⟩⟩,?_⟩
    · change SY.symm (L 0,z)=SY.symm (0,z)
      rw [map_zero]
    · exact congrArg Prod.snd (SY.apply_symm_apply (0,z))
  · rw [LinearMap.finrank_range_of_inj hU,Module.finrank_prod]
    change finrank ℂ (Fin (n-Fintype.card I)→ℂ)+finrank ℂ (I→ℂ)=n
    simp only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
    omega
  · rw [LinearMap.finrank_range_of_inj hJ]
    exact Module.finrank_fintype_fun_eq_card ℂ
  · have he : frameTop0203 SY Jref=LinearMap.id := by
      apply LinearMap.ext
      intro z
      exact congrArg Prod.fst (SY.apply_symm_apply (z,0))
    rw [he]
    exact Function.bijective_id
#print axioms x2_short_receiver_fixed_split0258
end RectangularH3.X2
