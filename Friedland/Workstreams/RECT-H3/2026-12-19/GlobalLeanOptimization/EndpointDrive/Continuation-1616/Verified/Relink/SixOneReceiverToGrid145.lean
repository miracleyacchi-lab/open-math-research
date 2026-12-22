import SixOneEpsLift145
import SixOneActualGrid143

/-! Exact ε/δ assembly in the two successive quotients. The input rank
conditions are on a single already-chosen raw family (after the common η
receiver configuration); only kernel coverage and actual-column
factorization are left as explicit geometric obligations. -/
namespace RectangularH3.FirstAxes.SixOne
open scoped BigOperators Matrix
open Polynomial Matrix
noncomputable section

theorem grid_of_common_receiver_reduction
    {a b c r : ℕ} {K I J D S V : Type*}
    [Fintype K] [Fintype I] [Fintype J] [Fintype D] [Fintype S]
    [AddCommGroup V] [Module ℂ V]
    (ownerQ : TensorCoords ℂ (Fin a) (Fin b) (Fin c) →ₗ[ℂ] (K → ℂ))
    (thirdQ : (K → ℂ) →ₗ[ℂ] V)
    (O : Matrix K I ℂ) (B P : Matrix K J ℂ) (W : Matrix J D ℂ)
    (R : Matrix I D ℂ) (hR : O*R=B*W)
    (hthird : ∀ t : K→ℂ,thirdQ t=0 → ∃ u,(epsActual O B P 0).mulVec u=t)
    (hreceiver : Function.Surjective
      (fun u => thirdQ ((Matrix.fromCols O (P*W)).mulVec u)))
    (base : Fin r→Fin a→ℂ) (v : ℂ→Fin r→Fin a→ℂ)
    (y : Fin r→Fin b→ℂ) (z : Fin r→Fin c→ℂ)
    (M : ℂ → Matrix (Fin a×Fin b×Fin c) S (Polynomial ℂ))
    (guard : ℂ→Polynomial ℂ) (hguard : ∀ ε,ε≠0 → (guard ε).eval 0≠0)
    (howner : ∀ ε,ε≠0 → ∀ T,ownerQ T=0 →
      ∃ w,((M ε).map (evalRingHom 0)).mulVec w=T)
    (hfactor : ∀ ε,ε≠0 → ∀ u : I ⊕ J→ℂ,
      ∃ w,ownerQ (((M ε).map (evalRingHom 0)).mulVec w)=(epsActual O B P ε).mulVec u)
    (hactual : ∀ ε δ,ε≠0 → δ≠0 → (guard ε).eval δ≠0 → ∀ j,
      ((M ε).map (evalRingHom δ)).col j ∈
        trueTangentSpan (fun i => radialFactor (base i) (v ε i) δ) y z) :
    GridSpan a b c r := by
  obtain ⟨ε,hε,hmid⟩ := eps_lift_from_common_receivers thirdQ O B P W R hR hthird hreceiver
  let M0 := (M ε).map (evalRingHom 0)
  have hfull : Function.Surjective M0.mulVec := by
    intro T
    obtain ⟨u,hu⟩ := hmid (ownerQ T)
    obtain ⟨w,hw⟩ := hfactor ε hε u
    have hk : ownerQ (T-M0.mulVec w)=0 := by
      rw [map_sub]
      change ownerQ T - ownerQ (((M ε).map (evalRingHom 0)).mulVec w)=0
      rw [hw,hu,sub_self]
    obtain ⟨v',hv'⟩ := howner ε hε _ hk
    refine ⟨v'+w,?_⟩
    rw [Matrix.mulVec_add]
    change ((M ε).map (evalRingHom 0)).mulVec v' + M0.mulVec w=T
    rw [hv',sub_add_cancel]
  exact grid_of_radial_polynomial_witness base (v ε) y z (M ε) hfull
    (guard ε) (hguard ε hε) (fun δ => hactual ε δ hε)

#print axioms grid_of_common_receiver_reduction
end
end RectangularH3.FirstAxes.SixOne
