import X2ShortRetained0245
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace RectangularH3.X2
open Module LinearMap
variable {k B Q T J Z : Type*} [Field k]
variable [Fintype B] [Fintype T] [AddCommGroup Z] [Module k Z] [FiniteDimensional k Z]

/-- The actual deleted third quotient, and the original basic/special
probe labels, supply the short branch's independent third directions.
Routine outgoing directions are not used or changed. -/
theorem choose_short_physical_third_0245
    (third : (J → k) →ₗ[k] Z) (ht : Function.Surjective third)
    (routine : Q → J → k) (hDim : Fintype.card B + Fintype.card T ≤ finrank k Z) :
    ∃ z : B ⊕ (Q ⊕ T) → J → k,
      (∀ q, z (.inr (.inl q)) = routine q) ∧
      LinearIndependent k (third ∘ z ∘ primaryEval0245 (B:=B) (Q:=Q) (T:=T)) := by
  classical
  let b := Pi.basisFun k (B⊕T)
  have hD : finrank k (B ⊕ T → k) ≤ finrank k Z := by
    rwa [Module.finrank_fintype_fun_eq_card,Fintype.card_sum]
  obtain ⟨F,hF⟩ := finrank_le_iff_exists_linearMap.mp hD
  choose y hy using fun i : B ⊕ T => ht (F (b i))
  let z : B ⊕ (Q ⊕ T) → J → k :=
    Sum.elim (fun b => y (.inl b)) (Sum.elim routine (fun t => y (.inr t)))
  have hY : third ∘ z ∘ primaryEval0245 = F ∘ b := by
    funext x
    cases x with
    | inl a => exact hy (.inl a)
    | inr t => exact hy (.inr t)
  refine ⟨z,fun q => rfl,?_⟩
  rw [hY]
  exact b.linearIndependent.map' F (LinearMap.ker_eq_bot.mpr hF)

end RectangularH3.X2
#print axioms RectangularH3.X2.choose_short_physical_third_0245
