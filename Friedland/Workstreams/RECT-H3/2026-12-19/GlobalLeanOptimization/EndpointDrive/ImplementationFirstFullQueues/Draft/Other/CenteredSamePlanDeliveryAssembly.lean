import CenteredLiteralPlanBands

namespace RectangularH3.Centered.FloorRoster.Plan
open Packet Histogram
variable {a b c r : ℕ}

/-- Use the actual confirmed run receipts for the selected plan. Delivery-only
arithmetic is a supplier, and cannot substitute for the cap of these receipts. -/
theorem grid_of_same_plan_delivery
    (D : Plan a b r) (ha : 4≤a) (hn : D.next=succ)
    (hc : ∀ g : Fin a, size r g + size r (reverse g ⟨0,by omega⟩)≤c)
    (hp : ∀ g, size r (reverse g ⟨1,by omega⟩)≤(D.cyclicBanks ha hn hc g).e)
    (hs : ∀ g, size r (reverse g ⟨2,by omega⟩)≤(D.cyclicBanks ha hn hc g).e)
    (u : ∀ g, DonorBands D (reverse g ⟨1,by omega⟩) g)
    (v : ∀ g, DonorBands D (reverse g ⟨2,by omega⟩) g)
    (S Y : Fin a → ℕ)
    (pu : ∀ g, runMoment (u g).receipt.data =
      S (reverse g ⟨1,by omega⟩)-Y (reverse g ⟨1,by omega⟩))
    (sv : ∀ g, runMoment (v g).receipt.data = Y (reverse g ⟨2,by omega⟩))
    (cap : ∀ g, actualRunCap (size r (reverse g ⟨1,by omega⟩))
       (size r (reverse g ⟨2,by omega⟩)) (D.cyclicBanks ha hn hc g).e
       (D.cyclicBanks ha hn hc g).k (u g).receipt.data (v g).receipt.data=true)
    (budget : ∀ g, (D.cyclicBanks ha hn hc g).e*(D.cyclicBanks ha hn hc g).k-
       (r-size r g-size r (reverse g ⟨0,by omega⟩)) ≤
       S (reverse g ⟨1,by omega⟩)-Y (reverse g ⟨1,by omega⟩)+
         Y (reverse g ⟨2,by omega⟩)) : GridSpan a b c r := by
  apply D.grid_of_literal_plan_bands ha hn hc hp hs u v cap
  intro g
  simpa only [pu g,sv g] using budget g

#print axioms grid_of_same_plan_delivery
end RectangularH3.Centered.FloorRoster.Plan
