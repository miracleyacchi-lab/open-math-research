import ElevenLiftingMinor

namespace RectangularH3.ElevenCore

variable {Y V : Type*} [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem lifting_surjective_of_section
    (A B : Y →ₗ[ℂ] V) (R : V →ₗ[ℂ] Y)
    (hR : A.comp R = LinearMap.id) :
    ∃ bad : Finset ℂ, ∀ z ∉ bad,
      Function.Surjective (z • A + B) := by
  classical
  let e := FiniteDimensional.finBasis ℂ V
  let C := LinearMap.toMatrix e e (B.comp R)
  obtain ⟨bad,hbad⟩ := lifting_pencil_finite_bad
    (1 : Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ)
    C (by simp)
  refine ⟨bad,?_⟩
  intro z hz
  let H := (z • A + B).comp R
  have hH : H = z • LinearMap.id + B.comp R := by
    simp [H, LinearMap.add_comp, LinearMap.smul_comp,hR]
  have hm : LinearMap.toMatrix e e H = z • 1 + C := by
    rw [hH]
    simp [C]
  have hd : LinearMap.det H ≠ 0 := by
    rw [← LinearMap.det_toMatrix e,hm]
    exact hbad z hz
  have hi : Function.Injective H :=
    (LinearMap.det_ne_zero_iff_injective).mp hd
  have hs : Function.Surjective H :=
    (LinearMap.injective_iff_surjective).mp hi
  intro v
  obtain ⟨w,hw⟩ := hs v
  exact ⟨R w,hw⟩

theorem four_slot_lifting_generic
    (F : Fin 4 → Y →ₗ[ℂ] V) (G : Y →ₗ[ℂ] V)
    (h : (⨆ i, (F i).range) = ⊤) :
    ∃ bad : Finset ℂ, ∀ z ∉ bad,
      Function.Surjective (fourRowSum (fun i => G + z • F i)) := by
  obtain ⟨R,hR⟩ := (fourRowSum F).exists_rightInverse_of_surjective
    (fourRowSum_surjective F h)
  obtain ⟨bad,hbad⟩ := lifting_surjective_of_section
    (fourRowSum F) (fourRowSum (fun _ => G)) R hR
  refine ⟨bad,?_⟩
  intro z hz
  rw [four_lifting_operator,add_comm]
  exact hbad z hz

#print axioms four_slot_lifting_generic
end RectangularH3.ElevenCore
