import CoreFanPrivateOpen195
import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace RectangularH3.FortyEight.SmallWide
noncomputable section

variable {K V Q I : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup Q] [Module K Q]

/-- Independent actual product rows admit arbitrary simultaneous images
in the same quotient, rather than independent choices of maps. -/
theorem linearMap_on_independent195 (v : I → V) (hv : LinearIndependent K v) (want : I → Q) :
    ∃ L : V →ₗ[K] Q, ∀ i, L (v i)=want i := by
  classical
  let A := Finsupp.linearCombination K v
  have hA : Function.Injective A := hv
  let E := LinearEquiv.ofInjective A hA
  let f : LinearMap.range A →ₗ[K] Q :=
    (Finsupp.linearCombination K want).comp E.symm.toLinearMap
  obtain ⟨L,hL⟩ := f.exists_extend
  refine ⟨L,fun i => ?_⟩
  have h := congrArg (fun M : LinearMap.range A →ₗ[K] Q => M (E (Finsupp.single i 1))) hL
  change L (A (Finsupp.single i 1)) =
    Finsupp.linearCombination K want (E.symm (E (Finsupp.single i 1))) at h
  rw [E.symm_apply_apply] at h
  simpa only [A,Finsupp.linearCombination_single,one_smul] using h

def privateRowInclude195 {S B : Type*} [DecidableEq S] (j : S) :
    (B → K) →ₗ[K] (S × B → K) where
  toFun v := fun q => if j=q.1 then v q.2 else 0
  map_add' u v := by
    ext q
    by_cases e : j=q.1 <;> simp [e]
  map_smul' r v := by
    ext q
    by_cases e : j=q.1 <;> simp [e]

theorem spareMaps_prescribed195 {S B : Type*} [DecidableEq S]
    (address : I ↪ S × B) (raw : I × B → ℂ)
    (hi : LinearIndependent ℂ (supportedPrivate195 address raw))
    [Module ℂ Q] (want : I → Q) :
    ∃ spare : S → (B → ℂ) →ₗ[ℂ] Q,
      ∀ i, spare (address i).1 (fun b => raw (i,b))=want i := by
  obtain ⟨L,hL⟩ := linearMap_on_independent195 _ hi want
  exact ⟨fun j => L.comp (privateRowInclude195 j),fun i => hL i⟩

#print axioms spareMaps_prescribed195
end
end RectangularH3.FortyEight.SmallWide
