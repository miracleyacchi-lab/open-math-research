import ElevenLiftingSurjective

namespace RectangularH3.ElevenCore

variable {Y V : Type*} [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- The common parameter and simultaneous prescription in SECOND §3.2,
with the four slots of ELEVEN §2. Slot independence is a separate
open condition, not asserted by this theorem. -/
theorem eleven_joint_lifting
    (F : Fin 4 → Y →ₗ[ℂ] V)
    (G : Fin 47 → Y →ₗ[ℂ] V)
    (h : (⨆ i, (F i).range) = ⊤) :
    ∃ lam : ℂ, lam ≠ 0 ∧
      Function.Surjective (fun v : Fin 47 → Fin 4 → Y =>
        fun j => fourRowSum (fun i => G j + lam • F i) (v j)) := by
  classical
  choose bad hbad using fun j : Fin 47 => four_slot_lifting_generic F (G j) h
  let S : Finset ℂ := insert 0 (Finset.univ.biUnion bad)
  obtain ⟨lam,hlam⟩ := Infinite.exists_notMem_finset S
  have hn : lam ≠ 0 := by
    intro he
    apply hlam
    simp [S,he]
  refine ⟨lam,hn,?_⟩
  intro c
  have hh (j : Fin 47) : lam ∉ bad j := by
    intro hj
    apply hlam
    apply Finset.mem_insert_of_mem
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hj⟩
  choose v hv using fun j : Fin 47 => hbad j lam (hh j) (c j)
  exact ⟨v,funext hv⟩

end RectangularH3.ElevenCore
