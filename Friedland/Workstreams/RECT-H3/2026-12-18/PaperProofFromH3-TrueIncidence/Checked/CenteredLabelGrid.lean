import CenteredRawHistogram
import CenteredHistogramLabels

namespace RectangularH3.Centered.Bank.PairBook
open Packet Histogram
noncomputable section
variable {a b c r : ℕ} {C : Round b r a} {g : Fin a} {B : Bank C g c}

def primaryWeight (P : PairBook B) (paint : ℕ → ℕ)
    (v : Fin (C.roster.n (B.idx P.primary.succ))) : ℕ :=
  rawWeight paint (C.core (B.idx P.primary.succ)) (C.diff (B.idx P.primary.succ)) g.val v.val

def secondaryWeight (P : PairBook B) (paint : ℕ → ℕ)
    (v : Fin (C.roster.n (B.idx P.secondary.succ))) : ℕ :=
  rawWeight paint (C.core (B.idx P.secondary.succ)) (C.diff (B.idx P.secondary.succ)) g.val v.val

/-- Check the two histograms on original donor evaluations, not on a copied
or sorted slot list. Thus the receipt refers to precisely the labels painted
by the same pair of masks used by the genuine rows. -/
theorem grid_of_label_histograms (B : ∀ g, Bank C g c) (P : ∀ g, PairBook (B g))
    (paint₁ paint₂ : Fin a → ℕ → ℕ)
    (h₁ : ∀ g (v : Fin (C.roster.n ((B g).idx (P g).primary.succ))),
      paint₁ g v.val = (C.color (C.roster.block ((B g).idx (P g).primary.succ) v)).val)
    (h₂ : ∀ g (v : Fin (C.roster.n ((B g).idx (P g).secondary.succ))),
      paint₂ g v.val = (C.color (C.roster.block ((B g).idx (P g).secondary.succ) v)).val)
    (cap : ∀ g t, t ≤ (B g).k + 1 →
      paddedCount (B g).e ((P g).primaryWeight (paint₁ g)) t +
      paddedCount (B g).e ((P g).secondaryWeight (paint₂ g)) ((B g).k+1-t) ≤ (B g).e)
    (demand : ∀ g, (B g).e * (B g).k - Fintype.card (SlotMap.Label (B g)) ≤ (P g).map.delivered) :
    GridSpan a b c r := by
  apply grid_of_raw_histograms B P paint₁ paint₂ h₁ h₂ _ demand
  intro g t ht
  change (above (padded (P g).first ((P g).primaryWeight (paint₁ g))) t).card +
    (above (padded (P g).second ((P g).secondaryWeight (paint₂ g))) ((B g).k+1-t)).card ≤ (B g).e
  rw [padded_count, padded_count]
  exact cap g t ht

#print axioms grid_of_label_histograms
end
end RectangularH3.Centered.Bank.PairBook
