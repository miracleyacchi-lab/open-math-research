import SixOneActualLimitDisjointRank
import SixOneActualRemovedLabels
import SixOneActualReceiverBudget
namespace RectangularH3.FirstAxes.SixOne
open Matrix Function
noncomputable section

theorem actualD1_removed_is_literal (k s : ℕ) :
    (fun g => Set.range (actualD1RemovedEmbed k s g)) =
      actualRemovedLabels (id : ActualD1Label k s → ActualD1Label k s)
        (fun l => l.1+1) (fun l => l.1+2) := by
  funext g
  rw [actualD1Removed_range]
  ext l
  change (l.1=g ∨ l.1+1=g ∨ l.1+2=g) ↔
    (l.1=g ∨ ∃ d : ActualD1Label k s, d=l ∧ (d.1+1=g ∨ d.1+2=g))
  simp

theorem actualD1_zero_eta_of_subbanks {k s U : ℕ}
    (Q : (g : Fin 6) → (Fin (3*k+s) → ℂ) →ₗ[ℂ] (Fin (d1ActualK k s g) → ℂ))
    (y : ActualD1Label k s → Fin (3*k+s) → ℂ)
    (z : ActualD1Label k s → Fin (2*(3*k+s)+U-1) → ℂ)
    (shift : ActualD1Label k s → ℂ) (vel : ActualD1Label k s → Fin 6 → ℂ)
    (same : (Sigma (ActualD1Neighbor k s)) → Bool)
    (w : (d : ActualD1Label k s) → ActualD1Neighbor k s d → ℂ)
    (frame : (g : Fin 6) → ResThird (fun v => Set.range (actualD1RemovedEmbed k s v)) z g ≃ₗ[ℂ]
      (Fin (d1ActualThirdWidth U g) → ℂ))
    {O P : Fin 6 → Type} [∀ g,Fintype (O g)] [∀ g,Fintype (P g)]
    (la : (g : Fin 6) → O g ↪ ActualD1Label k s)
    (ld : (g : Fin 6) → P g ↪ ActualD1Label k s)
    (τ : ActualD1Label k s → Fin 6) (hτ : ∀ g j, τ (ld g j)=g)
    (hoff : ∀ d j g, same ⟨d,j⟩ = true → g ≠ τ d →
      vel (actualD1Neighbor k s d j) g = vel d g)
    (hLocal : ∀ g, Surjective (actualReceiverSubbank
      (fun v => Set.range (actualD1RemovedEmbed k s v)) z frame
      (limitPhysicalBank Q y z id (actualD1Neighbor k s) shift vel same w) la ld τ hτ g).mulVec) :
    Surjective (fun u => actualThirdQ
      (actualRemovedLabels (id : ActualD1Label k s → ActualD1Label k s)
        (fun l => l.1+1) (fun l => l.1+2)) z
      ((limitPhysicalBank Q y z id (actualD1Neighbor k s) shift vel same w).mulVec u)) := by
  let P₀ := (fun v => Set.range (actualD1RemovedEmbed k s v))
  let P₁ := actualRemovedLabels (id : ActualD1Label k s → ActualD1Label k s)
        (fun l => l.1+1) (fun l => l.1+2)
  have e : P₀ = P₁ := actualD1_removed_is_literal k s
  let M := limitPhysicalBank Q y z id (actualD1Neighbor k s) shift vel same w
  have h : Surjective (fun u => actualThirdQ P₀ z (M.mulVec u)) :=
    actualLimit_disjoint_rank Q y z P₀ frame id (actualD1Neighbor k s) shift vel same w
      la ld τ hτ hoff hLocal
  exact (congrArg (fun R => Surjective (fun u => actualThirdQ R z (M.mulVec u))) e).mp h

end
end RectangularH3.FirstAxes.SixOne
