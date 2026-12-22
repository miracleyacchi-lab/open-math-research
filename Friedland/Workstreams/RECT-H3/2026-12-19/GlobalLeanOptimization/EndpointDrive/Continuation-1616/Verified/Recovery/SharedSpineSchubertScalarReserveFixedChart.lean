import SharedSpineSchubertScalarReserveChart
import Mathlib.LinearAlgebra.Dimension.Constructions
namespace RectangularH3.SharedSpine
open Module LinearMap
/-- The target coverage above is in a fixed finite format: the variable
complement of the original reserve has the prescribed b₀ coordinates. -/
theorem prescribed_full_normal_fixed_affine_chart
    {K Y D B : Type} [Field K] [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
    [AddCommGroup D] [Module K D] [DecidableEq B]
    (b₀ k f d : ℕ) (hb : finrank K Y = b₀ + k) (hfd : f ≤ d) (batch : Fin k → B)
    (A : Fin k → Fin f → Dual K (Y × D))
    (h : ∀ j, k + Fintype.card {i : Fin k // batch i = batch j} * f ≤ finrank K Y) :
    ∃ (M : ((Fin b₀ → K) × (Fin k → K)) ≃ₗ[K] Y)
      (H : Fin k → Fin d → Dual K ((Fin b₀ → K) × D))
      (lift : Fin k → Fin f → Fin k → K),
      (∀ i j, batch i = batch j → ∀ l, lift i l j = 0) ∧
      ∀ (i : Fin k) (l : Fin f) (z : Fin b₀ → K) (a : Fin k → K) (w : D),
        A i l (M (z,a),w) = H i (Fin.castLE hfd l) (z,w) + ∑ j, a j * lift i l j := by
  obtain ⟨Y₀,M,H,lift,hOwn,hA⟩ := prescribed_full_normal_affine_chart k f d hfd batch A h
  have hdim := M.finrank_eq
  rw [Module.finrank_prod,Module.finrank_pi,Fintype.card_fin,hb] at hdim
  have he : finrank K (Fin b₀ → K) = finrank K Y₀ := by
    rw [Module.finrank_pi,Fintype.card_fin]
    omega
  let e := LinearEquiv.ofFinrankEq (Fin b₀ → K) Y₀ he
  let M' := (e.prodCongr (LinearEquiv.refl K (Fin k → K))).trans M
  let H' := fun i j => (H i j).comp
    ((e.prodCongr (LinearEquiv.refl K D)).toLinearMap)
  exact ⟨M',H',lift,hOwn,fun i l z a w => hA i l (e z) a w⟩
#print axioms prescribed_full_normal_fixed_affine_chart
end RectangularH3.SharedSpine
