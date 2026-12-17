import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Data.Complex.Basic

/-! BOUNDARY quotient representatives: replace selections in the spans
of actual attainable evaluations by selections in the actual sets.
The proof preserves linear independence at each genuine replacement. -/
namespace RectangularH3.OddBoundary137

private theorem replace_one {V I : Type*} [AddCommGroup V] [Module ℂ V]
    [DecidableEq I] {g : I → V} (hg : LinearIndependent ℂ g) (i : I) {u : V}
    (hu : u ∉ Submodule.span ℂ (g '' ({i}ᶜ : Set I))) :
    LinearIndependent ℂ (Function.update g i u) := by
  let s : Set I := {i}ᶜ
  have hsame : Set.EqOn g (Function.update g i u) s := by
    intro j hj
    have hji : j ≠ i := by simpa [s] using hj
    exact (Function.update_of_ne hji u g).symm
  have himage : (Function.update g i u) '' s = g '' s := by
    ext b
    constructor <;> rintro ⟨j,hj,rfl⟩
    · exact ⟨j,hj,hsame hj⟩
    · exact ⟨j,hj,(hsame hj).symm⟩
  have hind : LinearIndepOn ℂ (Function.update g i u) s := (hg.linearIndepOn s).congr hsame
  have hnew : Function.update g i u i ∉ Submodule.span ℂ ((Function.update g i u) '' s) := by
    simpa only [Function.update_self,himage] using hu
  have hadd := hind.insert hnew
  rw [show insert i s = Set.univ by ext j; by_cases e : j=i <;> simp [s,e]] at hadd
  exact linearIndepOn_univ_iff.mp hadd

/-- Given independent representatives of the linear spans, choose
independent representatives of each actual set, at the same time. -/
theorem choose_actual_representatives {V I : Type*} [AddCommGroup V] [Module ℂ V]
    [Fintype I] {S : I → Set V} {v : I → V}
    (hv : LinearIndependent ℂ v) (hs : ∀ i, v i ∈ Submodule.span ℂ (S i)) :
    ∃ g : I → V, LinearIndependent ℂ g ∧ ∀ i, g i ∈ S i := by
  classical
  have lift : ∀ T : Finset I, ∃ g : I → V, LinearIndependent ℂ g ∧
      (∀ i, g i ∈ Submodule.span ℂ (S i)) ∧ ∀ i∈T, g i ∈ S i := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨v,hv,hs,by simp⟩
    | insert i T hi ih =>
      obtain ⟨g,hg,hsg,hT⟩ := ih
      let P := Submodule.span ℂ (g '' ({i}ᶜ : Set I))
      have hnot : g i ∉ P := hg.notMem_span_image (by simp)
      have hex : ∃ u∈S i, u∉P := by
        by_contra! h
        exact hnot ((Submodule.span_le.mpr h) (hsg i))
      obtain ⟨u,hu,hup⟩ := hex
      refine ⟨Function.update g i u,replace_one hg i hup,?_,?_⟩
      · intro j
        by_cases hj : j=i
        · subst j
          simpa using (Submodule.subset_span hu : u∈Submodule.span ℂ (S i))
        · simpa [Function.update_of_ne hj] using hsg j
      · intro j hjmem
        by_cases hj : j=i
        · subst j
          simpa using hu
        · have hjt : j∈T := (Finset.mem_insert.mp hjmem).resolve_left hj
          simpa [Function.update_of_ne hj] using hT j hjt
  obtain ⟨g,hg,_,hall⟩ := lift Finset.univ
  exact ⟨g,hg,fun i => hall i (Finset.mem_univ i)⟩

#print axioms choose_actual_representatives
end RectangularH3.OddBoundary137
