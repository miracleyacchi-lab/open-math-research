import SixOneActualRemovedHthird
import SixOneActualExactHR
import SixOneActualReceiverBudget
import SixOneActualRosterLabels
import SixOneEtaActualEntry
namespace RectangularH3.FirstAxes.SixOne
open Matrix Function Module SixOneLiteralOwner
open scoped BigOperators
noncomputable section

abbrev ThinD1K (k s : ℕ) (g : Fin 6) := Fin (d1ActualK k s g)
abbrev ThinD1C (k s U : ℕ) := Fin (2*(3*k+s)+U-1)
abbrev ThinD1T (k s U : ℕ) := Sigma (fun g : Fin 6 => ThinD1K k s g × Fin (d1ActualThirdWidth U g))

def actualD1ThinRemoved (k s : ℕ) :=
  actualRemovedLabels (id : ActualD1Label k s → ActualD1Label k s)
    (fun l => l.1+1) (fun l => l.1+2)

structure ActualD1EtaDataThin (k s U : ℕ) where
  Q : (g : Fin 6) → (Fin (3*k+s) → ℂ) →ₗ[ℂ] (ThinD1K k s g → ℂ)
  Y : (g : Fin 6) → Basis (Fin (d1ActualM k s g)) ℂ (LinearMap.ker (Q g))
  z : ActualD1Label k s → ThinD1C k s U → ℂ
  base : ActualD1Label k s → ℂ
  shift : ActualD1Label k s → ℂ
  vel : ActualD1Label k s → Fin 6 → ℂ
  same : Sigma (ActualD1Neighbor k s) → Bool
  w : (d : ActualD1Label k s) → ActualD1Neighbor k s d → ℂ
  frame : ((r : Sigma (ThinD1K k s)) → (ThinD1C k s U → ℂ) ⧸
    SixOneThirdRemoved.removed (fun t => actualD1ThinRemoved k s t.1) z r) ≃ₗ[ℂ] (ThinD1T k s U → ℂ)
  hQ : ∀ g, Surjective (Q g)
  hPivot : ∀ (d : ActualD1Label k s) (t₁ : ThinD1K k s (d.1+1) → ℂ) (t₂ : ThinD1K k s (d.1+2) → ℂ),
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
  hzero : let y : ActualD1Label k s → Fin (3*k+s) → ℂ := fun l => (Y l.1 l.2).val
    Surjective (fun u => actualThirdQ (actualD1ThinRemoved k s) z
      ((Matrix.fromCols (actualSixOneO Q y z)
        ((Matrix.of fun (r : ownerIndex (Fin 6) (ThinD1C k s U) (ThinD1K k s))
          (j : Sigma (ActualD1Neighbor k s)) =>
          (Q r.1 (y (actualD1Neighbor k s j.1 j.2)) r.2.1 * z j.1 r.2.2) *
          (if same j then (vel (actualD1Neighbor k s j.1 j.2) r.1 - vel j.1 r.1) /
            (shift (actualD1Neighbor k s j.1 j.2) - shift j.1) else 0)) *
           literalKernelWeights w)).mulVec u))
end
end RectangularH3.FirstAxes.SixOne
