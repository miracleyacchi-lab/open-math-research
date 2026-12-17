
import FourierFullBlock130

/-! Small geometry interface, independent of the scalar allocation,
conic coordinates, or the H3 defect argument. -/
namespace RectangularH3.FortyEight.Mixed.Fourier129
open Matrix MvPolynomial
noncomputable section

def BatchWitness132 {r a b c : ℕ} {I : Type*} [DecidableEq I]
    (owner : Fin r → I) (slice : Fin c → I) (i : I) : Prop :=
  ∃ pivot : Fin r → Fin b, ∃ z : Raw r a b c,
    Function.Injective ((literalBatchV owner slice i pivot).map
      (eval (supported owner slice z))).mulVec

def MainGeometry132 : Prop :=
  ∀ {r a b c p g s : ℕ} {I : Type} [DecidableEq I]
    {owner : Fin r → I} {slice : Fin c → I} {i : I},
    (Fin p ≃ Slices slice i) → 0 < p → p ≤ b → 0 < g →
    0 < s → s < p → 2*g+3 ≤ a → r ≤ a*b →
    g*p+s ≤ r → (g*p+s)*b ≤ p*(a*b-r) →
    Fintype.card (Labels owner i) ≤ g*p+s →
    BatchWitness132 (a := a) (b := b) owner slice i

def ShortGeometry132 : Prop :=
  ∀ {r a b c p g s : ℕ} {I : Type} [DecidableEq I]
    {owner : Fin r → I} {slice : Fin c → I} {i : I},
    (Fin p ≃ Slices slice i) → 0 < p → p < b → 0 < g → g*p ≤ b →
    0 < s → s < p → g+3 ≤ a → r ≤ a*b →
    g*p+s ≤ r → (g*p+s)*b ≤ p*(a*b-r) →
    Fintype.card (Labels owner i) ≤ g*p+s →
    BatchWitness132 (a := a) (b := b) owner slice i
end
end RectangularH3.FortyEight.Mixed.Fourier129
