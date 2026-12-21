import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic

namespace RectangularH3.ThirdG9
open Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

variable (X : Submodule K V) (Y : Submodule K (Dual K V))

abbrev g7LeftLiftSpace := Y.dualCoannihilator
abbrev g7RightLiftSpace := X.dualAnnihilator
abbrev g7LeftCentre := X.comap (g7LeftLiftSpace Y).subtype
abbrev g7RightCentre := Y.comap (g7RightLiftSpace X).subtype

def g7EvalBeforeQuot : g7LeftLiftSpace Y →ₗ[K] Dual K (g7RightLiftSpace X) where
  toFun x := x.val |> fun v => (Module.Dual.eval K V v).comp (g7RightLiftSpace X).subtype
  map_add' x y := by
    ext f
    exact map_add f.val x.val y.val
  map_smul' k x := by
    ext f
    exact map_smul f.val k x.val

theorem g7_before_left_ker :
    (g7EvalBeforeQuot X Y).ker = g7LeftCentre X Y := by
  ext x
  rw [LinearMap.mem_ker]
  change (g7EvalBeforeQuot X Y) x = 0 ↔ x.val ∈ X
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff X x.val]
  exact ⟨fun h f hf => LinearMap.congr_fun h ⟨f,hf⟩,
    fun h => LinearMap.ext fun f => h f.val f.property⟩

theorem g7_before_right_ker [Module.Finite K V] :
    (g7EvalBeforeQuot X Y).flip.ker = g7RightCentre X Y := by
  ext f
  rw [LinearMap.mem_ker]
  change (g7EvalBeforeQuot X Y).flip f = 0 ↔ f.val ∈ Y
  have hy : f.val ∈ Y ↔ ∀ x ∈ Y.dualCoannihilator, f.val x = 0 := by
    calc
      f.val ∈ Y ↔ f.val ∈ Y.dualCoannihilator.dualAnnihilator := by
        rw [Subspace.dualCoannihilator_dualAnnihilator_eq]
      _ ↔ _ := Submodule.mem_dualAnnihilator f.val
  rw [hy]
  exact ⟨fun h x hx => LinearMap.congr_fun h ⟨x,hx⟩,
    fun h => LinearMap.ext fun x => h x.val x.property⟩

#print axioms g7_before_left_ker
#print axioms g7_before_right_ker
end RectangularH3.ThirdG9
