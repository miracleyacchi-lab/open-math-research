import CenteredFixedBandPaint
import CenteredLiteralPlanBands

namespace RectangularH3.Centered
namespace FloorRoster.Plan
open Packet
noncomputable section
variable {a b r : ℕ}

/-- Construct both compressed bands of one actual donor. Each hypothesis is
about the literal paint of the same Plan, not merely its total mass. -/
def donorBandsOfFixedTokenPaint (D : Plan a b r) (i g : Fin a)
    (f₁ k₁ n₁ T₁ f₂ k₂ n₂ T₂ : ℕ) (bit₁ bit₂ : Bool)
    (hk₁ : k₁ ≤ n₁) (hk₂ : k₂ ≤ n₂)
    (hT₁ : T₁ ≤ k₁*(n₁-k₁)) (hT₂ : T₂ ≤ k₂*(n₂-k₂))
    (hw₁ : f₁+n₁ ≤ size r i-D.tail i) (hw₂ : f₂+n₂ ≤ D.tail i)
    (hd₁ : f₁+n₁ ≤ D.diff i) (hd₂ : f₂+n₂ ≤ D.diff i)
    (hp₁ : ∀ j, j < size r i-D.tail i →
      ((j < D.diff i ∧ flagsSeenBy (D.paint i) 0 g.val j = true) ↔
        (bit₁ = true ∧ j < f₁) ∨ ∃ l : Fin k₁, j = f₁+(fixedTokenPick hk₁ hT₁ l).val))
    (hp₂ : ∀ j, j < D.tail i →
      ((j < D.diff i ∧ flagsSeenBy (D.paint i) (size r i-D.tail i) g.val j = true) ↔
        (bit₂ = true ∧ j < f₂) ∨ ∃ l : Fin k₂, j = f₂+(fixedTokenPick hk₂ hT₂ l).val)) :
    DonorBands D i g where
  x := literalTokenBlocks (size r i-D.tail i) f₁ (T₁/k₁) k₁ (T₁%k₁) bit₁
  y := literalTokenBlocks (D.tail i) f₂ (T₂/k₂) k₂ (T₂%k₂) bit₂
  hx := fixedTokenBlocks_eq_bandFlags hk₁ hT₁ hw₁ bit₁ _ hp₁
  hy := fixedTokenBlocks_eq_bandFlags hk₂ hT₂ hw₂ bit₂ _ hp₂
  hxx := fixedTokenBlocks_admissible hk₁ hT₁ hd₁ bit₁
  hyy := fixedTokenBlocks_admissible hk₂ hT₂ hd₂ bit₂

#print axioms donorBandsOfFixedTokenPaint
end
end FloorRoster.Plan
end RectangularH3.Centered
