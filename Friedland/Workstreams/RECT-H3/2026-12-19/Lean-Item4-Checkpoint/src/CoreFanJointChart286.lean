import CoreFanRecordVelocity281
import SmallWideCoreGraphSurj154

/-! Exact CORE_FANS graph tangent and scalar reserve slots in one source
tangent space. The two map identities are obligations on the literal joint
chart, not consequences of record density. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix
noncomputable section

variable {G : Type*} [Fintype G] [DecidableEq G]
variable {n q R : G → ℕ} {p k s h B : ℕ}
variable {T : Type*} [AddCommGroup T] [Module ℂ T]

theorem fan_actual_joint_chart286 (D : Blocks149 n q R p)
    (P : Fin p → (Out149 q → ℂ) →ₗ[ℂ] (Out149 q → ℂ))
    (hOff : ∀ i : Fin p, k ≤ i.val → P i = 0)
    (hKill : ∀ i : Fin p, i.val < k → ∀ j, P i (D.globalF i j) = 0)
    (hRad : LinearIndependent ℂ (literalRadial149 D))
    (hKer : LinearMap.ker (coreQuotient152 D) =
      Submodule.span ℂ (Set.range (literalRadial149 D)))
    (hOrd : ∀ g g' (Z : Fin (R g) → Fin (q g') → ℂ), OrderedCotangent149 D k g g' Z → Z = 0)
    (mark : Fin k ↪ Fin p)
    (Fcore : Fin h → Matrix (Out149 q) (Fin B) ℂ)
    (Fbase : ReserveNonmark192 mark s → Matrix (Out149 q) (Fin B) ℂ)
    (hCore : Function.Surjective
      (Matrix.of (fun j (v : Fin h × Fin B) => Fcore v.1 j v.2)).mulVec)
    (graph : ℂ → T →ₗ[ℂ] LinearMap.range (graphProject154 (n := n) P))
    (scalar : ℂ → T →ₗ[ℂ] (ReserveNonmark192 mark s → Out149 q → ℂ))
    (hLift : ∀ lambda : ℂ, lambda ≠ 0 →
      ∃ (u : coreVelocities154 D →ₗ[ℂ] T)
        (v : (ReserveNonmark192 mark s → Fin h × Fin B → ℂ) →ₗ[ℂ] T),
        (graph lambda).comp u = graphDifferential154 D P ∧
        (graph lambda).comp v = 0 ∧
        (scalar lambda).comp v = fanScalarVelocity281 lambda Fcore Fbase) :
    ∃ lambda : ℂ, lambda ≠ 0 ∧ Function.Surjective ((graph lambda).prod (scalar lambda)) := by
  classical
  obtain ⟨lambda,hl,hv⟩ := fan_scalar_velocity_onto281 Fcore Fbase hCore
  obtain ⟨u,v,hu,hg,hs⟩ := hLift lambda hl
  have hG := graph_differential_surjective154 D P hOff hKill hRad hKer hOrd
  have ontoG : Function.Surjective (graph lambda) := by
    intro y
    obtain ⟨z,hz⟩ := hG y
    refine ⟨u z, ?_⟩
    exact (LinearMap.congr_fun hu z).trans hz
  exact ⟨lambda,hl,fan_joint_velocity281 (graph lambda) (scalar lambda) v
    (fanScalarVelocity281 lambda Fcore Fbase) ontoG hg hs hv⟩

#print axioms fan_actual_joint_chart286
end
end RectangularH3.FortyEight.SmallWide
