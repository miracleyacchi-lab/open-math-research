import PaperSlotInterpolate67
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Fintype.Sum

namespace RectangularH3.Paper
open Module
section
variable {K V I J : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem eval_independent_duals76 {ι : Type*} (f : ι → Module.Dual K V)
    (hf : LinearIndependent K f) : Function.Surjective (fun v : V => fun i => f i v) := by
  intro y
  obtain ⟨g,hg⟩ := interpolate_independent hf y
  let v := (Module.evalEquiv K V).symm g
  refine ⟨v,funext (fun i => ?_)⟩
  change f i ((Module.evalEquiv K V).symm g) = y i
  rw [Module.apply_evalEquiv_symm_apply,hg]

theorem two_independent_arms76 [Fintype I] [Fintype J]
    (f : I → Module.Dual K V) (g : J → Module.Dual K V)
    (hf : LinearIndependent K f) (hg : LinearIndependent K g)
    (hd : Disjoint (Submodule.span K (Set.range f)) (Submodule.span K (Set.range g))) :
    let T : V →ₗ[K] ((I ⊕ J) → K) := LinearMap.pi (Sum.elim f g)
    Function.Surjective T ∧
      finrank K (LinearMap.ker T) + (Fintype.card I+Fintype.card J)=finrank K V := by
  let T : V →ₗ[K] ((I ⊕ J) → K) := LinearMap.pi (Sum.elim f g)
  have hT : Function.Surjective T := eval_independent_duals76 (Sum.elim f g) (hf.sum_type hg hd)
  refine ⟨hT,?_⟩
  have h := T.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hT,finrank_top,finrank_fintype_fun_eq_card,Fintype.card_sum] at h
  rwa [add_comm]
end
#print axioms two_independent_arms76
end RectangularH3.Paper
