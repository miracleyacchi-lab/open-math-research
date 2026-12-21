import HigherIndependentRawTwoMark
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace RectangularH3.LowDeficit
open RectangularH3.SharedSpine RectangularH3.SharedSpine.Literal
open Module Matrix LinearMap
noncomputable section

/-- The actual selected pair tangent in the quotient by the common
original radials. -/
def higherPhysicalPairTangent {a b r : ℕ}
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (i : Fin r) :
    Submodule ℂ (Pair a b ⧸ radialSpan x y) :=
  LinearMap.range ((radialSpan x y).mkQ.comp (pairDLinear (x i) (y i)))

/-- The accepted original two-mark matrix excludes a common conormal
in the very same radial quotient. -/
theorem higher_raw_pair_no_common_normal0941
    {a b r : ℕ} (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (s : Bool → Fin r) (hraw : Function.Injective (higherRawTwoMark x y s).mulVec)
    (ell : Dual ℂ (Pair a b ⧸ radialSpan x y))
    (hell : ∀ i, ell ∈ (higherPhysicalPairTangent x y (s i)).dualAnnihilator) :
    ell = 0 := by
  classical
  let R := radialSpan x y
  let φ := ell.comp R.mkQ
  let e := rawPairDualCoordinate (K:=ℂ) (a:=a) (b:=b)
  have hm (i : Bool) : (rawPairNormalConstraint x y (s i)).mulVec (e φ) = 0 := by
    apply (rawPairNormalConstraint_kernel_literal x y (s i) (e φ)).mpr
    constructor
    · intro j
      change (∑ ij : Fin a × Fin b, radial (x j) (y j) ij.1 ij.2 * rawPairDualCoordinate φ ij) = 0
      rw [← rawPairDualCoordinate_pairing]
      have hrad : R.mkQ (radial (x j) (y j)) = 0 := LinearMap.mem_ker.mp (by
        rw [Submodule.ker_mkQ]
        exact Submodule.subset_span ⟨j,rfl⟩)
      change ell (R.mkQ (radial (x j) (y j))) = 0
      rw [hrad,map_zero]
    · intro u v
      change (∑ ij : Fin a × Fin b,
        pairD (x (s i)) u (y (s i)) v ij.1 ij.2 * rawPairDualCoordinate φ ij) = 0
      rw [← rawPairDualCoordinate_pairing]
      change ell (R.mkQ (pairD (x (s i)) u (y (s i)) v)) = 0
      exact (Submodule.mem_dualAnnihilator _).mp (hell i) _ ⟨(u,v),rfl⟩
  have hz : (higherRawTwoMark x y s).mulVec (e φ) = 0 := by
    funext j
    exact congrFun (hm j.1) j.2
  have hφ : φ = 0 := e.injective (hraw (hz.trans (by simp)))
  apply LinearMap.ext
  intro u
  obtain ⟨v,rfl⟩ := R.mkQ_surjective u
  exact DFunLike.congr_fun hφ v

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- One crossed-cell vector is evaluated against both incident actual
planes; the input is not duplicated. -/
def higherTwoOwnerEval (A B : Submodule ℂ (Dual ℂ V)) : V →ₗ[ℂ] Dual ℂ (A × B) :=
  ((A.subtype.coprod B.subtype).dualMap).comp (Module.evalEquiv ℂ V).toLinearMap

theorem higher_two_owner_eval_literal0941 (A B : Submodule ℂ (Dual ℂ V))
    (v : V) (f : A × B) :
    higherTwoOwnerEval A B v f = f.1.val v + f.2.val v := rfl

theorem higher_two_owner_eval_surjective0941 (A B : Submodule ℂ (Dual ℂ V)) (h : Disjoint A B) :
    Function.Surjective (higherTwoOwnerEval A B) := by
  have hi : Function.Injective (A.subtype.coprod B.subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_coprod_of_disjoint_range, Submodule.ker_subtype,
      Submodule.ker_subtype, Submodule.prod_bot]
    rwa [Submodule.range_subtype,Submodule.range_subtype]
  exact (LinearMap.dualMap_surjective_of_injective hi).comp (Module.evalEquiv ℂ V).surjective

/-- A real two-owner cell in the HIGHER §1 no-discount branch loses
exactly the two original dimensions. This holds for the actual Z on
each fibre point, and does not require A or B to be sampled freely. -/
theorem higher_actual_cross_double_cost0941
    {a b r : ℕ} (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (s : Bool → Fin r) (hraw : Function.Injective (higherRawTwoMark x y s).mulVec)
    (Z : Submodule ℂ (Dual ℂ (Pair a b ⧸ radialSpan x y))) :
    let A := Z ⊓ (higherPhysicalPairTangent x y (s false)).dualAnnihilator
    let B := Z ⊓ (higherPhysicalPairTangent x y (s true)).dualAnnihilator
    Function.Surjective (higherTwoOwnerEval A B) ∧
      finrank ℂ (LinearMap.ker (higherTwoOwnerEval A B)) +
        (finrank ℂ A + finrank ℂ B) = finrank ℂ (Pair a b ⧸ radialSpan x y) := by
  dsimp only
  let A := Z ⊓ (higherPhysicalPairTangent x y (s false)).dualAnnihilator
  let B := Z ⊓ (higherPhysicalPairTangent x y (s true)).dualAnnihilator
  have hd : Disjoint A B := disjoint_iff_inf_le.mpr (by
    intro F hF
    have ha : F ∈ A := hF.1
    have hb : F ∈ B := hF.2
    rw [Submodule.mem_bot]
    apply higher_raw_pair_no_common_normal0941 x y s hraw
    intro i
    cases i
    · exact ha.2
    · exact hb.2)
  have hs := higher_two_owner_eval_surjective0941 A B hd
  refine ⟨hs,?_⟩
  have h := (higherTwoOwnerEval A B).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,Subspace.dual_finrank_eq,Module.finrank_prod,add_comm] at h
  exact h

#print axioms higher_raw_pair_no_common_normal0941
#print axioms higher_two_owner_eval_literal0941
#print axioms higher_two_owner_eval_surjective0941
#print axioms higher_actual_cross_double_cost0941
end
end RectangularH3.LowDeficit
