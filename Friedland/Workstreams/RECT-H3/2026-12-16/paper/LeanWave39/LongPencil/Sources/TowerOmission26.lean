import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Combinatorics.Matroid.Rank.ENat

/-! A polynomial equation over the common parameters makes at least
    one coordinate redundant in the algebraic matroid over the base. -/
namespace RectangularH3.FortyEight
open Set Algebra AlgebraicIndependent MvPolynomial
variable {K E A : Type*} [CommRing K] [Field E] [Algebra K E] [FaithfulSMul K E]

theorem omit_of_dependent26 (D : Set E) (x : A → E) (hx : Function.Injective x)
    (h : ¬ AlgebraicIndependent (Algebra.adjoin K D) x) :
    ∃ j, x j ∈ (AlgebraicIndependent.matroid K E).closure
      (D ∪ (x '' {j}ᶜ)) := by
  let F := Algebra.adjoin K D
  let M := AlgebraicIndependent.matroid F E
  obtain ⟨S,hS⟩ := M.exists_isBasis (range x) (by simp [M])
  have hi : ¬ M.Indep (range x) := by
    intro hi
    apply h
    exact AlgebraicIndependent.of_subtype_range hx
      ((matroid_indep_iff.mp hi) : AlgebraicIndependent F Subtype.val)
  have hneq : S ≠ range x := fun he => hi (he ▸ hS.indep)
  obtain ⟨v,hv,hvs⟩ := not_subset.mp (fun hs => hneq (subset_antisymm hS.subset hs))
  obtain ⟨j,rfl⟩ := hv
  let T := x '' ({j}ᶜ : Set A)
  have hST : S ⊆ T := by
    intro u hu
    obtain ⟨i,rfl⟩ := hS.subset hu
    refine ⟨i, ?_, rfl⟩
    simp only [mem_compl_iff, mem_singleton_iff]
    rintro rfl
    exact hvs hu
  have hvcl : x j ∈ M.closure T := M.closure_mono hST
    (hS.subset_closure (mem_range_self j))
  change x j ∈ (AlgebraicIndependent.matroid F E).closure T at hvcl
  refine ⟨j,?_⟩
  rw [matroid_closure_eq] at hvcl ⊢
  have he : (Algebra.adjoin F T).restrictScalars K = Algebra.adjoin K (D ∪ T) := by
    change (Algebra.adjoin (Algebra.adjoin K D) T).restrictScalars K = _
    rw [← Algebra.adjoin_union_eq_adjoin_adjoin]
  change x j ∈ Subalgebra.algebraicClosure (Algebra.adjoin K (D ∪ T)) E
  rw [← he]
  exact hvcl

theorem omit_of_equation26 (D : Set E) (x : A → E) (hx : Function.Injective x)
    (f : MvPolynomial A (Algebra.adjoin K D)) (hf : f ≠ 0) (he : aeval x f = 0) :
    ∃ j, x j ∈ (AlgebraicIndependent.matroid K E).closure
      (D ∪ (x '' {j}ᶜ)) :=
  omit_of_dependent26 D x hx fun hi => hf (hi.eq_zero_of_aeval_eq_zero f he)

#print axioms omit_of_equation26
end RectangularH3.FortyEight
