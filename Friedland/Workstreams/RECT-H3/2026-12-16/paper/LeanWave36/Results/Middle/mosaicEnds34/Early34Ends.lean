import Early34Mosaic
import Early33Ends
import WideAllThird35

/-! Thin endpoint reduction: the large atlas remains a separate dependency.
The new obligations are obtained by applying actual mosaics and exact
denominator charts, not by counting covered keys in an external table. -/
namespace RectangularH3.Middle34
open Wide29 Middle29 Middle33 SplitBatch27.Upper35

def Height (_a _b c R : ℕ) : Prop :=
  c∣3*R ∨ c∣4*R

instance (a b c R : ℕ) : Decidable (Height a b c R) := by
  unfold Height
  infer_instance

theorem Height.grid {a b c : ℕ} (hs : Strict a b c)
    (h : Height a b c (expected a b c)) : GridSpan a b c (expected a b c) := by
  exact every_through_four hs h

def Unplaced (a b : ℕ) : Prop :=
  ∀ d, L a b + 3 ≤ d → d ≤ 3*b →
    let t := endFor a b d
    Strict a b t → 2*L a b ≤ t+5 → expected a b t = a*b-d →
    simple a b t = false → ¬ShortPencil.Wide.Certified a b t → ¬Rebate a b t →
    ¬Height a b t (a*b-d) → ¬Mosaic a b t (a*b-d) →
    GridSpan a b t (expected a b t)

theorem unplaced_iff {a b : ℕ} : DeficitEnds a b ↔ Unplaced a b := by
  refine unpaid_iff.trans ?_
  constructor
  · exact fun h d lo hi hs hc he h₁ h₂ h₃ _ _ => h d lo hi hs hc he h₁ h₂ h₃
  intro h d lo hi
  dsimp only
  intro hs hc he h₁ h₂ h₃
  by_cases hh : Height a b (endFor a b d) (a*b-d)
  · rw [←he] at hh
    exact Height.grid hs hh
  by_cases hm : Mosaic a b (endFor a b d) (a*b-d)
  · rw [he]
    exact hm.grid
  exact h d lo hi hs hc he h₁ h₂ h₃ hh hm

theorem upper_after_mosaic {a b c : ℕ} (ha : 13≤a) (hs : Strict a b c)
    (hc : 2*L a b≤c+5) (hd : deficit a b c≤3*b)
    (h : Unplaced a b) : GridSpan a b c (expected a b c) :=
  upper_of_endpoints ha hs hc hd (unplaced_iff.mpr h)

theorem wing_after_mosaic {a b : ℕ} (ha : 13≤a) (mid : Interior a b) :
    (∀ c, Strict a b c → GridSpan a b c (expected a b c)) ↔
      ShortEnds a b ∧ Unplaced a b :=
  (two_strips ha mid).trans (and_congr Iff.rfl unplaced_iff)

#print axioms unplaced_iff
#print axioms upper_after_mosaic
#print axioms wing_after_mosaic
end RectangularH3.Middle34
