import ElevenJointLifting
import ElevenLocalDensity

namespace RectangularH3.ElevenCore
open Set

/-- SECOND §3.2 needs dense prescriptions, not every prescription
with independent slots. Continuity and surjectivity suffice. -/
theorem joint_lifting_dense_prescriptions
    {Y V : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ Y] [FiniteDimensional ℂ V]
    (F : Fin 4 → Y →ₗ[ℂ] V)
    (G : Fin 47 → Y →ₗ[ℂ] V)
    (h : (⨆ i, (F i).range) = ⊤)
    (S : Set (Fin 47 → Fin 4 → Y)) (hS : Dense S) :
    ∃ lam : ℂ, lam ≠ 0 ∧
      Dense {c : Fin 47 → V | ∃ v ∈ S,
        (fun j => fourRowSum (fun i => G j + lam • F i) (v j)) = c} := by
  obtain ⟨lam,hn,hs⟩ := eleven_joint_lifting F G h
  let L : (Fin 47 → Fin 4 → Y) → (Fin 47 → V) :=
    fun v j => fourRowSum (fun i => G j + lam • F i) (v j)
  have hc : Continuous L := by
    apply continuous_pi
    intro j
    exact (fourRowSum (fun i => G j + lam • F i)).continuous_of_finiteDimensional.comp
      (continuous_apply j)
  refine ⟨lam,hn,?_⟩
  intro c
  obtain ⟨v,rfl⟩ := hs c
  have hv : v ∈ closure S := hS v
  have hi := (hc.image_closure_subset_closure_image S) (show L v ∈ L '' closure S from ⟨v,hv,rfl⟩)
  exact hi

end RectangularH3.ElevenCore
