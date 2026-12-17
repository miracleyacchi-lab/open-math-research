import ActualMixedFromHessian142
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! FORTYEIGHT's local invariant is the radical of the Hessian restricted
to the actual kernel of the conormal's pair evaluation. -/
namespace RectangularH3.FortyEight.Mixed
open Matrix Module MvPolynomial Submodule
noncomputable section
variable {r a b c : ℕ}

abbrev PairEvalKernel143 (z : Marks r a b c → ℂ) (T : TensorIndex a b c → ℂ) (t : Fin r) :=
  LinearMap.ker (pairD z T t).mulVecLin

def restrictedPairHessian143 (z : Marks r a b c → ℂ) (T : TensorIndex a b c → ℂ) (t : Fin r) :
    PairEvalKernel143 z T t →ₗ[ℂ] Module.Dual ℂ (PairEvalKernel143 z T t) :=
  (PairEvalKernel143 z T t).subtype.dualMap.comp
    ((dotProductEquiv ℂ (PairIndex a b)).toLinearMap.comp
      ((pairH z T t).mulVecLin.comp (PairEvalKernel143 z T t).subtype))

theorem restrictedPairHessian_apply143 (z : Marks r a b c → ℂ)
    (T : TensorIndex a b c → ℂ) (t : Fin r) (u v : PairEvalKernel143 z T t) :
    restrictedPairHessian143 z T t u v = (v : PairIndex a b → ℂ) ⬝ᵥ
      ((pairH z T t) *ᵥ (u : PairIndex a b → ℂ)) := by
  change ((pairH z T t) *ᵥ (u : PairIndex a b → ℂ)) ⬝ᵥ (v : PairIndex a b → ℂ) = _
  exact dotProduct_comm _ _

theorem restrictedPairHessian_kernel143 (z : Marks r a b c → ℂ)
    (T : TensorIndex a b c → ℂ) (t : Fin r) :
    (LinearMap.ker (restrictedPairHessian143 z T t)).map (PairEvalKernel143 z T t).subtype =
      radical z T t := by
  ext u
  constructor
  · rintro ⟨v,hv,rfl⟩
    refine ⟨LinearMap.mem_ker.mp v.property,fun eta hEta => ?_⟩
    let e : PairEvalKernel143 z T t := ⟨eta,LinearMap.mem_ker.mpr hEta⟩
    change (e : PairIndex a b → ℂ) ⬝ᵥ ((pairH z T t) *ᵥ (v : PairIndex a b → ℂ)) = 0
    rw [← restrictedPairHessian_apply143 z T t v e]
    exact DFunLike.congr_fun (LinearMap.mem_ker.mp hv) e
  · rintro ⟨hd,hh⟩
    let v : PairEvalKernel143 z T t := ⟨u,LinearMap.mem_ker.mpr hd⟩
    refine ⟨v,LinearMap.mem_ker.mpr ?_,rfl⟩
    ext e
    rw [restrictedPairHessian_apply143]
    exact hh e (LinearMap.mem_ker.mp e.property)

/-- Signed dimension identity of the paper: m + w + j + 2 = a + b.
No unrelated ambient Hessian rank is substituted for the restricted rank. -/
theorem actualProjectedHessianRank143 (z : Marks r a b c → ℂ)
    (T : TensorIndex a b c → ℂ) (t : Fin r) (hT : IsConormal133 z T)
    (hx : xAt z t ≠ 0) (hy : yAt z t ≠ 0)
    (htran : LinearMap.range (pairLift (xAt z t) (yAt z t)) ⊓ allRadials z =
      span ℂ {radial (xAt z t) (yAt z t)}) :
    finrank ℂ (ProjectedContact133 z T t) + (pairD z T t).rank +
      finrank ℂ (LinearMap.range (restrictedPairHessian143 z T t)) + 2 = a+b := by
  have hd := (pairD z T t).mulVecLin.finrank_range_add_finrank_ker
  rw [show finrank ℂ (PairIndex a b → ℂ) = a + b by simp] at hd
  have hj := (restrictedPairHessian143 z T t).finrank_range_add_finrank_ker
  have he := restrictedPairHessian_kernel143 z T t
  have hrad := (PairEvalKernel143 z T t).finrank_map_subtype_eq
    (LinearMap.ker (restrictedPairHessian143 z T t))
  rw [he] at hrad
  have hm := radical_dimension z T hT t hx hy (allRadials z) htran
  change finrank ℂ (ProjectedContact133 z T t) + 2 = _ at hm
  change (pairD z T t).rank + finrank ℂ (PairEvalKernel143 z T t) = _ at hd
  omega

theorem actualProjectedHessianBound143 (h : Strict a b c)
    (T : ConormalWord133 (expected a b c) a b c)
    (hT : ∀ z, IsConormal133 z (eval z ∘ T)) {n p : ℕ}
    (f : Fin p ↪ Fin (expected a b c))
    (hcost : Contact.Generic (fun z => ∀ i, n +
      (pairD z (eval z ∘ T) (f i)).rank +
      finrank ℂ (LinearMap.range (restrictedPairHessian143 z (eval z ∘ T) (f i))) + 2 ≤ a+b)) :
    Contact.Generic (fun z => ∀ i, n ≤ finrank ℂ (ProjectedContact133 z (eval z ∘ T) (f i))) := by
  have ha := h.first
  have hb := h.ordered₁
  have hR := actual_radial_open132 (c := c) (strict_radial_room132 h)
  have htr := transverse_open132 (c := c) (⟨0,by omega⟩ : Fin a) (⟨0,by omega⟩ : Fin b)
    (strict_screen_room132 h)
  apply ((hR.and htr).and hcost).mono
  rintro z ⟨⟨hRz,htrz⟩,hz⟩ i
  obtain ⟨hx,hy⟩ := coordinates_nonzero_of_radial132 z hRz (f i)
  have he := actualProjectedHessianRank143 z (eval z ∘ T) (f i) (hT z) hx hy (htrz (f i))
  have hs := hz i
  omega

#print axioms restrictedPairHessian_kernel143
#print axioms actualProjectedHessianRank143
#print axioms actualProjectedHessianBound143
end
end RectangularH3.FortyEight.Mixed
