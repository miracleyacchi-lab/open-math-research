import SixOneActualLimitDisjointRank
import SixOneActualReceiverBudget
import SixOneActualRosterLabels
import SixOneEtaActualEntry
namespace RectangularH3.FirstAxes.SixOne
open Matrix Function Module
open scoped BigOperators
noncomputable section

abbrev D1K (k s : ℕ) (g : Fin 6) := Fin (d1ActualK k s g)
abbrev D1C (k s U : ℕ) := Fin (2*(3*k+s)+U-1)
abbrev D1T (k s U : ℕ) := Sigma (fun g : Fin 6 => D1K k s g × Fin (d1ActualThirdWidth U g))

def actualD1RoutedRemoved (k s : ℕ) :=
  actualRemovedLabels (id : ActualD1Label k s → ActualD1Label k s)
    (fun l => l.1+1) (fun l => l.1+2)

structure ActualD1EtaData (k s U : ℕ) where
  Q : (g : Fin 6) → (Fin (3*k+s) → ℂ) →ₗ[ℂ] (D1K k s g → ℂ)
  Y : (g : Fin 6) → Basis (Fin (d1ActualM k s g)) ℂ (LinearMap.ker (Q g))
  z : ActualD1Label k s → D1C k s U → ℂ
  base : ActualD1Label k s → ℂ
  shift : ActualD1Label k s → ℂ
  vel : ActualD1Label k s → Fin 6 → ℂ
  same : Sigma (ActualD1Neighbor k s) → Bool
  w : (d : ActualD1Label k s) → ActualD1Neighbor k s d → ℂ
  frame : ((r : Sigma (D1K k s)) → (D1C k s U → ℂ) ⧸
    SixOneThirdRemoved.removed (fun t => actualD1RoutedRemoved k s t.1) z r) ≃ₗ[ℂ] (D1T k s U → ℂ)
  hQ : ∀ g, Surjective (Q g)
  hPivot : ∀ (d : ActualD1Label k s) (t₁ : D1K k s (d.1+1) → ℂ) (t₂ : D1K k s (d.1+2) → ℂ),
    ∃ (u : ActualD1Neighbor k s d → ℂ) (α β : ℂ),
    (∀ r, α * Q (d.1+1) (Y d.1 d.2).val r +
      ∑ j, Q (d.1+1) (Y (actualD1Neighbor k s d j).1 (actualD1Neighbor k s d j).2).val r * u j = t₁ r) ∧
    (∀ r, β * Q (d.1+2) (Y d.1 d.2).val r +
      ∑ j, Q (d.1+2) (Y (actualD1Neighbor k s d j).1 (actualD1Neighbor k s d j).2).val r * u j = t₂ r)
  h₁ : ∀ d, ∃ α : ℂ, ∀ r,
    ∑ j, Q (d.1+1) (Y (actualD1Neighbor k s d j).1 (actualD1Neighbor k s d j).2).val r * w d j =
      α * Q (d.1+1) (Y d.1 d.2).val r
  h₂ : ∀ d, ∃ β : ℂ, ∀ r,
    ∑ j, Q (d.1+2) (Y (actualD1Neighbor k s d j).1 (actualD1Neighbor k s d j).2).val r * w d j =
      β * Q (d.1+2) (Y d.1 d.2).val r
  hc : ∀ j, same j = true → base (actualD1Neighbor k s j.1 j.2) - base j.1 = 0
  hd : ∀ j, (SixOneEta.den (same j) (base (actualD1Neighbor k s j.1 j.2) - base j.1)
    (shift (actualD1Neighbor k s j.1 j.2) - shift j.1)).eval 0 ≠ 0
  hzero : Surjective (fun u => actualThirdQ (actualD1RoutedRemoved k s) z
    ((limitPhysicalBank Q (fun l => (Y l.1 l.2).val) z id
      (actualD1Neighbor k s) shift vel same w).mulVec u))
end
end RectangularH3.FirstAxes.SixOne
