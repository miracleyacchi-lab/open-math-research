import CenteredMaskWeight

namespace RectangularH3.Centered.Bank.PairBook
open Packet
noncomputable section
variable {a b c r : ℕ} {C : Round b r a} {g : Fin a} {B : Bank C g c}

def rawPrimary (P : PairBook B) (paint : ℕ → ℕ) (k : Fin B.e) : ℕ :=
  ∑ v, if P.first v = k then
    rawWeight paint (C.core (B.idx P.primary.succ)) (C.diff (B.idx P.primary.succ)) g.val v.val
  else 0

def rawSecondary (P : PairBook B) (paint : ℕ → ℕ) (k : Fin B.e) : ℕ :=
  ∑ v, if P.second v = k then
    rawWeight paint (C.core (B.idx P.secondary.succ)) (C.diff (B.idx P.secondary.succ)) g.val v.val
  else 0

theorem primary_raw (P : PairBook B) (paint : ℕ → ℕ)
    (h : ∀ v : Fin (C.roster.n (B.idx P.primary.succ)),
      paint v.val = (C.color (C.roster.block (B.idx P.primary.succ) v)).val) :
    P.primaryLoad = P.rawPrimary paint := by
  funext k
  unfold primaryLoad rawPrimary
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [weight_eq P.map P.primary (by simp [map,active]) paint h]

theorem secondary_raw (P : PairBook B) (paint : ℕ → ℕ)
    (h : ∀ v : Fin (C.roster.n (B.idx P.secondary.succ)),
      paint v.val = (C.color (C.roster.block (B.idx P.secondary.succ) v)).val) :
    P.secondaryLoad = P.rawSecondary paint := by
  funext k
  unfold secondaryLoad rawSecondary
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [weight_eq P.map P.secondary (by simp [map,active]) paint h]

/-- Direct continuation from decoded numerical mask colors. No sorted order
or preassigned filler rows are part of the receipt. -/
theorem grid_of_raw_histograms (B : ∀ g, Bank C g c) (P : ∀ g, PairBook (B g))
    (paint₁ paint₂ : Fin a → ℕ → ℕ)
    (h₁ : ∀ g (v : Fin (C.roster.n ((B g).idx (P g).primary.succ))),
      paint₁ g v.val = (C.color (C.roster.block ((B g).idx (P g).primary.succ) v)).val)
    (h₂ : ∀ g (v : Fin (C.roster.n ((B g).idx (P g).secondary.succ))),
      paint₂ g v.val = (C.color (C.roster.block ((B g).idx (P g).secondary.succ) v)).val)
    (cap : ∀ g t, t ≤ (B g).k + 1 →
      (Histogram.above ((P g).rawPrimary (paint₁ g)) t).card +
      (Histogram.above ((P g).rawSecondary (paint₂ g)) ((B g).k + 1 - t)).card ≤ (B g).e)
    (demand : ∀ g, (B g).e * (B g).k - Fintype.card (SlotMap.Label (B g)) ≤ (P g).map.delivered) :
    GridSpan a b c r := by
  apply grid_of_histograms B P _ demand
  intro g t ht
  rw [primary_raw (P g) (paint₁ g) (h₁ g),secondary_raw (P g) (paint₂ g) (h₂ g)]
  exact cap g t ht

#print axioms grid_of_raw_histograms
end
end RectangularH3.Centered.Bank.PairBook
