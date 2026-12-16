import ContactOpen
import Mathlib.Data.Finsupp.Encodable
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Data.Fintype.EquivFin

/-! Algebraically independent finite marks can be chosen over any
    countable domain in an uncountable field. -/
namespace RectangularH3.FortyEight
open Algebra Set
variable {K E I : Type*} [CommRing K] [IsDomain K] [Field E]
  [Algebra K E] [FaithfulSMul K E] [Countable K] [Uncountable E] [Fintype I]

theorem independent_marks27 : ∃ z : I → E, AlgebraicIndependent K z := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis K E
  have hInf : Infinite s := by
    by_contra h
    let _ : Finite s := not_infinite_iff_finite.mp h
    let F := Algebra.adjoin K (range ((↑) : s → E))
    have : Countable (MvPolynomial s K) := by
      exact AddMonoidAlgebra.coeffEquiv.injective.countable
    let _ : Countable F := hs.1.aevalEquiv.surjective.countable
    have hA (x : E) : IsAlgebraic F x := hs.isAlgebraic.1 _
    let _ : Countable {y : E | IsAlgebraic F y} := (Algebraic.countable F E).to_subtype
    have hemb : Function.Injective (fun x => (⟨x,hA x⟩ : {y : E | IsAlgebraic F y})) :=
      fun _ _ he => congrArg Subtype.val he
    exact (not_countable (α := E)) hemb.countable
  let _ : Infinite s := hInf
  let u := (Fintype.equivFin I).toEmbedding.trans (Fin.valEmbedding.trans (Infinite.natEmbedding s))
  exact ⟨Subtype.val ∘ u,hs.1.comp u u.injective⟩

#print axioms independent_marks27

open MvPolynomial

omit [Uncountable E] in
theorem countable_base27 (R : Type*) [CommRing R] [Countable R] [Algebra R E]
    (D : Finset E) : Countable (Algebra.adjoin R (D : Set E)) := by
  rw [Algebra.adjoin_eq_range]
  have : Countable (MvPolynomial (↥D) R) := by
    exact AddMonoidAlgebra.coeffEquiv.injective.countable
  exact (AlgHom.rangeRestrict_surjective (MvPolynomial.aeval ((↑) : ↥D → E) : MvPolynomial (↥D) R →ₐ[R] E)).countable

omit [IsDomain K] in
theorem open_independent27 {P : (I → E) → Prop} (h : Contact.Generic P) :
    ∃ x : I → E, P x ∧ AlgebraicIndependent K x := by
  classical
  obtain ⟨f,hf,hp⟩ := h
  let F := Algebra.adjoin K (f.coeffs : Set E)
  let _ : Countable F := countable_base27 K f.coeffs
  obtain ⟨z,hz⟩ := independent_marks27 (K := F) (E := E) (I := I)
  have hm : f ∈ range (MvPolynomial.map (algebraMap F E)) := by
    apply MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
    intro x hx
    exact ⟨⟨x, Algebra.subset_adjoin hx⟩,rfl⟩
  obtain ⟨g,hg⟩ := hm
  have hn : eval z f ≠ 0 := by
    rw [← hg,eval_map]
    intro he
    have hz' := hz.eq_zero_of_aeval_eq_zero g he
    rw [hz',map_zero] at hg
    exact hf hg.symm
  refine ⟨z,hp _ hn,hz.restrictScalars ?_⟩
  intro a b hab
  exact FaithfulSMul.algebraMap_injective K E (congrArg (algebraMap F E) hab)

#print axioms open_independent27
end RectangularH3.FortyEight
