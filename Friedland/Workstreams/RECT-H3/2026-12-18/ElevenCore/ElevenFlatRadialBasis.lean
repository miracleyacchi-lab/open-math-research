import ElevenCoreBlockWitness
import ElevenFlatConcreteJoint

namespace RectangularH3.ElevenCore
open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Products supported in disjoint column blocks remain independent
when assembled in the common ambient space. -/
theorem independent_block_family
    {W : I → Type*} [∀ s, AddCommGroup (W s)]
    [∀ s, Module ℂ (W s)]
    {J : I → Type*} [∀ s, Fintype (J s)]
    (p : ∀ s, J s → W s)
    (hp : ∀ s, LinearIndependent ℂ (p s)) :
    LinearIndependent ℂ
      (fun j : Σ s, J s => Pi.single j.1 (p j.1 j.2)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  have hs := congrFun hc j.1
  rw [Fintype.sum_sigma] at hs
  have he : ∑ k : J j.1, c ⟨j.1,k⟩ • p j.1 k = 0 := by
    simpa [Finset.sum_apply, Pi.single_apply] using hs
  exact (Fintype.linearIndependent_iff.mp (hp j.1))
    (fun k => c ⟨j.1,k⟩) he j.2

theorem flat_radial_independent
    (typ : I → Fin 5) (x : ProductVariable I → ℂ)
    (hp : ∀ s, LinearIndependent ℂ
      (radialFamily x s (blockWidth (typ s)) (blockHeight (typ s)))) :
    LinearIndependent ℂ
      (fun j : Σ s, Fin (8*blockWidth (typ s)-blockHeight (typ s)) =>
        flattenAmbient (fun t => blockWidth (typ t))
          (Pi.single j.1 (radialFamily x j.1
            (blockWidth (typ j.1)) (blockHeight (typ j.1)) j.2))) := by
  classical
  exact (independent_block_family _ hp).map'
    (flattenAmbient (fun t => blockWidth (typ t))).toLinearMap
    (LinearMap.ker_eq_bot.mpr (flattenAmbient _).injective)

#print axioms independent_block_family
#print axioms flat_radial_independent

end RectangularH3.ElevenCore
