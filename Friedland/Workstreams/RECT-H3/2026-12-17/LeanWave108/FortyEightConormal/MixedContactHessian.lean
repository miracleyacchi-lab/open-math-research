import MixedContactConormal
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# Actual Jacobian relations and restricted Hessian radicals

The bilinear pairing uses transpose, not conjugate transpose. The conormal
T is held fixed when differentiating M. When M is the Jacobian, this is
the Hessian of the scalar contraction of the original map by T.
-/
namespace RectangularH3.FortyEight.Mixed
open Matrix MvPolynomial
open scoped Matrix
noncomputable section
variable {σ I J U V : Type*} [Fintype I] [Fintype J] [Fintype U] [Fintype V]

def contractedJet (M : Matrix I J (MvPolynomial σ ℂ)) (z : σ → ℂ)
    (T : I → ℂ) : Matrix σ J ℂ :=
  fun d => (((M.map (pderiv d)).map (eval z))ᵀ).mulVec T

/-- A true relation is annihilated by every conormal Hessian at a point
    of maximal Jacobian rank, with no hypothesis on the conormal rank. -/
theorem true_jet (M : Matrix I J (MvPolynomial σ ℂ)) (z : σ → ℂ)
    (hm : ∀ x, Gale.rankC (M.map (eval x)) ≤ Gale.rankC (M.map (eval z)))
    (T : I → ℂ) (ht : ((M.map (eval z))ᵀ).mulVec T = 0)
    (u : J → ℂ) (hu : (M.map (eval z)).mulVec u = 0) :
    (contractedJet M z T).mulVec u = 0 := by
  funext d
  obtain ⟨v,hv⟩ := jet_range28 M z hm d u hu
  change (M.map (eval z)).mulVec v = _ at hv
  change ((((M.map (pderiv d)).map (eval z))ᵀ).mulVec T) ⬝ᵥ u = 0
  rw [dotProduct_comm, dotProduct_transpose_mulVec, ← hv,
    ← dotProduct_transpose_mulVec, ht, dotProduct_zero]

/-- Bilinear factorization over the image of D, including rank-deficient D. -/
theorem image_transpose_iff (D : Matrix V U ℂ) (w : U → ℂ) :
    (∃ v, Dᵀ *ᵥ v = w) ↔ ∀ η, D *ᵥ η = 0 → η ⬝ᵥ w = 0 := by
  classical
  constructor
  · rintro ⟨v,rfl⟩ η hη
    rw [dotProduct_transpose_mulVec,hη,dotProduct_zero]
  · intro h
    have hw : dotProductEquiv ℂ U w ∈ LinearMap.range D.mulVecLin.dualMap := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker,Submodule.mem_dualAnnihilator]
      intro η hη
      exact (dotProduct_comm w η).trans (h η (LinearMap.mem_ker.mp hη))
    obtain ⟨f,hf⟩ := hw
    obtain ⟨v,rfl⟩ := (dotProductEquiv ℂ V).surjective f
    refine ⟨v, (dotProductEquiv ℂ U).injective ?_⟩
    rw [← hf]
    apply LinearMap.ext
    intro η
    change (Dᵀ *ᵥ v) ⬝ᵥ η = v ⬝ᵥ (D *ᵥ η)
    rw [dotProduct_comm, dotProduct_transpose_mulVec]

/-- The projection of the full block Hessian kernel is *exactly* the
    radical of H restricted to ker D. There is no claim that it coincides
    with the projection of the original Jacobian kernel. -/
theorem project_radical (H : Matrix U U ℂ) (D : Matrix V U ℂ) (u : U → ℂ) :
    (∃ v : V → ℂ, (fromBlocks H Dᵀ D 0) *ᵥ (Sum.elim u v) = 0) ↔
      D *ᵥ u = 0 ∧ ∀ η, D *ᵥ η = 0 → η ⬝ᵥ (H *ᵥ u) = 0 := by
  have he (v : V → ℂ) :
      (fromBlocks H Dᵀ D 0) *ᵥ (Sum.elim u v) =
        Sum.elim (H *ᵥ u + Dᵀ *ᵥ v) (D *ᵥ u) := by
    rw [fromBlocks_mulVec,zero_mulVec,add_zero]
    rfl
  constructor
  · rintro ⟨v,hv⟩
    rw [he] at hv
    have h1 : H *ᵥ u + Dᵀ *ᵥ v = 0 := funext (fun i => congrFun hv (.inl i))
    refine ⟨funext (fun j => congrFun hv (.inr j)),(image_transpose_iff D _).mp ⟨-v,?_⟩⟩
    rw [mulVec_neg]
    exact (eq_neg_of_add_eq_zero_left h1).symm
  · rintro ⟨hu,hh⟩
    obtain ⟨v,hv⟩ := (image_transpose_iff D _).mpr hh
    refine ⟨-v,?_⟩
    rw [he,mulVec_neg,hv,add_neg_cancel,hu]
    funext i
    cases i <;> rfl

#print axioms true_jet
#print axioms image_transpose_iff
#print axioms project_radical
end
end RectangularH3.FortyEight.Mixed
