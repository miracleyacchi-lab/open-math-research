import CenteredPaintRunReceipt

namespace RectangularH3.Centered
open Histogram

def actual_paint_run_receipt_at_size (paint : ℕ → ℕ) (n k d q g : ℕ)
    (hn : n=k+q) (hd : d≤k)
    (x y : List (Bool × ℕ))
    (hx : expandBits x=bandFlags (flagsSeenBy paint 0 g) d k)
    (hy : expandBits y=bandFlags (flagsSeenBy paint k g) d q)
    (hxx : admissibleBlocks d 0 x) (hyy : admissibleBlocks d 0 y) :
    ActualRunReceipt (fun v : Fin n => rawWeight paint k d g v.val) := by
  subst n
  exact actual_paint_run_receipt paint k d q g hd x y hx hy hxx hyy

namespace FloorRoster.Plan
open Packet
noncomputable section
variable {a b c r : ℕ}

/-- Block metadata certifies the literal `Plan.paint` output; the cap
checker cannot certify any other mask or alter a donor's ordered labels. -/
structure DonorBands (D : Plan a b r) (i g : Fin a) where
  x : List (Bool × ℕ)
  y : List (Bool × ℕ)
  hx : expandBits x=bandFlags (flagsSeenBy (D.paint i) 0 g.val)
    (D.diff i) (size r i-D.tail i)
  hy : expandBits y=bandFlags (flagsSeenBy (D.paint i) (size r i-D.tail i) g.val)
    (D.diff i) (D.tail i)
  hxx : admissibleBlocks (D.diff i) 0 x
  hyy : admissibleBlocks (D.diff i) 0 y

def DonorBands.receipt {D : Plan a b r} {i g : Fin a} (B : DonorBands D i g) :
    ActualRunReceipt (fun v : Fin (size r i) =>
      rawWeight (D.paint i) (size r i-D.tail i) (D.diff i) g.val v.val) :=
  actual_paint_run_receipt_at_size (D.paint i) _ _ _ _ _ (by have := D.tailFits i; omega)
    (D.protectedCore i).le B.x B.y B.hx B.hy B.hxx B.hyy

/-- End-to-end adapter from compressed blocks of the actual plan's masks.
The only remaining inputs are the two actual bands and arithmetic checks. -/
theorem grid_of_literal_plan_bands (D : Plan a b r) (ha : 4≤a) (hn : D.next=succ)
    (hc : ∀ g : Fin a, size r g + size r (reverse g ⟨0,by omega⟩)≤c)
    (hp : ∀ g, size r (reverse g ⟨1,by omega⟩)≤(D.cyclicBanks ha hn hc g).e)
    (hs : ∀ g, size r (reverse g ⟨2,by omega⟩)≤(D.cyclicBanks ha hn hc g).e)
    (u : ∀ g, DonorBands D (reverse g ⟨1,by omega⟩) g)
    (v : ∀ g, DonorBands D (reverse g ⟨2,by omega⟩) g)
    (cap : ∀ g, actualRunCap (size r (reverse g ⟨1,by omega⟩))
        (size r (reverse g ⟨2,by omega⟩)) (D.cyclicBanks ha hn hc g).e
        (D.cyclicBanks ha hn hc g).k (u g).receipt.data (v g).receipt.data=true)
    (mass : ∀ g, (D.cyclicBanks ha hn hc g).e*(D.cyclicBanks ha hn hc g).k-
        (r-size r g-size r (reverse g ⟨0,by omega⟩))≤
        runMoment (u g).receipt.data+runMoment (v g).receipt.data) :
    GridSpan a b c r :=
  D.grid_of_same_plan_runs ha hn hc hp hs (fun g => (u g).receipt) (fun g => (v g).receipt)
    cap mass

#print axioms grid_of_literal_plan_bands
end
end FloorRoster.Plan
end RectangularH3.Centered
