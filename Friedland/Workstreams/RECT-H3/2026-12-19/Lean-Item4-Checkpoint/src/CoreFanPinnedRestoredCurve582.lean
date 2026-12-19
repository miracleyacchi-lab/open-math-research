import CoreFanPrivateSeedRebase579
import CoreFanPhysicalRestoredTest388

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Filter
open scoped Topology Matrix
noncomputable section

variable {p s k B : ℕ} {O T : Type} [Fintype O] [DecidableEq O]
  [AddCommGroup T] [Module ℂ T]

def pinnedRestoreCurve582 (mark : Fin k ↪ Fin p)
    (scalar : ℂ → ReserveNonmark192 mark s × O → ℂ)
    (priv : ℂ → FanPrivate344 (Fin k) O (Fin B))
    (P : Fin k → Matrix (Fin B) O ℂ)
    (G : PhysicalPrivateGen388 k B) :
    ℂ → PhysicalMixedCell387 mark s B → O → ℂ :=
  fun t cell o => match cell with
    | .inl i => scalar t (i,o)
    | .inr (i,j) => (priv t i * ((P i * priv t i)⁻¹ * (1+t • G i)) : Matrix O (Fin B) ℂ) o j

/-- Restoring the actual private columns on the same physical curve gives
the exact derivative fed to the rank comparator. The fixed frame in the
derivative is the normalized frame at the seed, not the probe frame. -/
theorem pinned_restore_curve_derivative582 (mark : Fin k ↪ Fin p)
    (scalar : ℂ → ReserveNonmark192 mark s × O → ℂ)
    (priv : ℂ → FanPrivate344 (Fin k) O (Fin B))
    (F : FanPrivate344 (Fin k) O (Fin B))
    (P : Fin k → Matrix (Fin B) O ℂ)
    (J : T →ₗ[ℂ] (((ReserveNonmark192 mark s × O) → ℂ) ×
      range (fanPrivateProject344 (higherPrivateNormalize579 (priv 0) P) P)))
    (v : T) (G : PhysicalPrivateGen388 k B)
    (hPriv : ∀ᶠ t in 𝓝 (0:ℂ),∀ i, IsUnit (P i*priv t i).det)
    (hs : ∀ i, HasDerivAt (fun t => scalar t i) ((J v).1 i) 0)
    (hGraph : ∀ i o j, HasDerivAt (fun t => (higherPhysicalGraph431 F (priv t) P).val i o j)
      ((J v).2.val i o j) 0) :
    ∀ cell o, HasDerivAt (fun t => pinnedRestoreCurve582 mark scalar priv P G t cell o)
      (physicalMixedRestoreDerivative388 mark (higherPrivateNormalize579 (priv 0) P) P J (v,G) cell o) 0 := by
  intro cell o
  rcases cell with i | ⟨i,j⟩
  · exact hs (i,o)
  · have hD := higher_private_normalization_derivative579 F priv P hPriv (J v).2.val hGraph
    have h := physical_private_chart_jet373 (fun t => higherPrivateNormalize579 (priv t) P)
      (higherPrivateNormalize579 (priv 0) P) (J v).2.val G rfl hD i o j
    change HasDerivAt
      (fun t => (priv t i * ((P i * priv t i)⁻¹ * (1+t • G i)) : Matrix O (Fin B) ℂ) o j)
      (((J v).2.val i + higherPrivateNormalize579 (priv 0) P i * G i : Matrix O (Fin B) ℂ) o j) 0
    simpa only [higherPrivateNormalize579,Matrix.mul_assoc] using h

#print axioms pinned_restore_curve_derivative582
end
end RectangularH3.FortyEight.SmallWide
