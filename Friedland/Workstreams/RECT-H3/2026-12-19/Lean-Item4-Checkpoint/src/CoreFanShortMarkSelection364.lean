import CoreFanContactTensor286
import Mathlib.Data.Fintype.EquivFin

/-! The actual open test for k projected other marks also controls every
shorter prefix. Its index set is extended inside the same outside-label
list, not by choosing new points. -/
namespace RectangularH3.FortyEight.SmallWide

theorem fan_independent_of_short_actual_selection364
    {K V I J : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Fintype I] [Fintype J] (f : I → V) (k : ℕ)
    (hk : k≤Fintype.card I)
    (hAll : ∀ t : Fin k ↪ I, LinearIndependent K (fun i => f (t i)))
    (e : J ↪ I) (hJ : Fintype.card J≤k) :
    LinearIndependent K (fun i => f (e i)) := by
  classical
  let s := Finset.univ.map e
  have hs : s.card≤k := by simpa [s] using hJ
  obtain ⟨t,hst,_,ht⟩ := Finset.exists_subsuperset_card_eq (t:=Finset.univ) (Finset.subset_univ s)
    hs (by simpa using hk)
  let a : ↥t ≃ Fin k := Fintype.equivFinOfCardEq (by simpa using ht)
  let b : Fin k ↪ I := a.symm.toEmbedding.trans (Function.Embedding.subtype _)
  let c : J ↪ ↥t := ⟨fun j => ⟨e j,hst (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩)⟩,
    fun _ _ he => e.injective (congrArg Subtype.val he)⟩
  have hi := (hAll b).comp (c.trans a.toEmbedding) (c.trans a.toEmbedding).injective
  have heq : (fun i => f (b i)) ∘ c.trans a.toEmbedding = (fun i => f (e i)) := by
    funext i
    change f (a.symm (a (c i))).val = f (e i)
    rw [a.symm_apply_apply]
    rfl
  rw [heq] at hi
  exact hi

#print axioms fan_independent_of_short_actual_selection364
end RectangularH3.FortyEight.SmallWide
