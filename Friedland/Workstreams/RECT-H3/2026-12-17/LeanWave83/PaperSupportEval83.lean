import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Span.Basic

namespace RectangularH3.Paper
variable {K P Q I : Type*} [Field K] [AddCommGroup P] [Module K P]
  [AddCommGroup Q] [Module K Q]

def labelledSupportEval83 (f : I → P) : (P →ₗ[K] Q) →ₗ[K] (I → Q) where
  toFun D i := D (f i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem labelledSupportEval_injective83 (f : I → P)
    (hf : Submodule.span K (Set.range f)=⊤) :
    Function.Injective (labelledSupportEval83 (K:=K) (Q:=Q) f) := by
  intro D C h
  have hs : Submodule.span K (Set.range f) ≤ LinearMap.ker (D-C) := by
    apply Submodule.span_le.2
    rintro _ ⟨i,rfl⟩
    change D (f i)-C (f i)=0
    exact sub_eq_zero.mpr (congrFun h i)
  rw [hf] at hs
  apply LinearMap.ext
  intro x
  have hx : x ∈ LinearMap.ker (D-C) := hs (Submodule.mem_top : x ∈ (⊤ : Submodule K P))
  exact sub_eq_zero.mp hx

#print axioms labelledSupportEval_injective83
end RectangularH3.Paper
