import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic

namespace RectangularH3.SmallWide.SplitKernel152

variable {F I D E C : Type*} [Field F]

/-- Restriction to explicit labels, without choosing a row order. -/
def labelMap (j : D → I) : (I → F) →ₗ[F] (D → F) where
  toFun u := u ∘ j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A smaller label set can be filled arbitrarily whenever an explicit
containing set of full-size labels has invertible coordinate restriction. -/
theorem restrict_surjective (W : Submodule F (I → F))
    (j : D → I) (e : E ↪ D)
    (h : Function.Surjective ((labelMap (F:=F) j).comp W.subtype)) :
    Function.Surjective ((labelMap (F:=F) (j ∘ e)).comp W.subtype) := by
  classical
  intro z
  let w : D → F := fun d => if hd : ∃ i : E, e i = d then z (Classical.choose hd) else 0
  obtain ⟨x, hx⟩ := h w
  refine ⟨x, funext fun i => ?_⟩
  change (x : I → F) (j (e i)) = z i
  have hwi : (∃ r : E, e r = e i) := ⟨i,rfl⟩
  have hh := congrFun hx (e i)
  change (x : I → F) (j (e i)) = w (e i) at hh
  rw [hh]
  simp only [w, dif_pos hwi]
  exact congrArg z (e.injective (Classical.choose_spec hwi))

theorem restrict_core_injective (W : Submodule F (I → F))
    (j : C → I) (e : D → C)
    (h : Function.Injective ((labelMap (F:=F) (j ∘ e)).comp W.subtype)) :
    Function.Injective ((labelMap (F:=F) j).comp W.subtype) := by
  intro x y hxy
  apply h
  funext i
  exact congrFun hxy (e i)

/-- The surviving tail kernel has the exact rank after conditioning, and
is injective on the core coordinates. This does not assert independence
after an additional projection at another receiver. -/
theorem remaining_kernel (W : Submodule F (I → F))
    [FiniteDimensional F W] [Fintype E]
    (earlier : E → I) (core : C → I)
    (he : Function.Surjective ((labelMap (F:=F) earlier).comp W.subtype))
    (hc : Function.Injective ((labelMap (F:=F) core).comp W.subtype)) :
    let H := LinearMap.ker ((labelMap (F:=F) earlier).comp W.subtype)
    Module.finrank F H + Fintype.card E = Module.finrank F W ∧
    Function.Injective (((labelMap (F:=F) core).comp W.subtype).comp H.subtype) := by
  let A := (labelMap (F:=F) earlier).comp W.subtype
  change Module.finrank F (LinearMap.ker A) + Fintype.card E = Module.finrank F W ∧ _
  constructor
  · have h := A.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr he, finrank_top, Module.finrank_fintype_fun_eq_card] at h
    omega
  · exact hc.comp Subtype.val_injective

#print axioms restrict_surjective
#print axioms remaining_kernel

end RectangularH3.SmallWide.SplitKernel152
