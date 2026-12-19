import CenteredPhysicalTicketRead
import CenteredSamePlanRunGate

namespace RectangularH3.Centered
open Histogram

/-- The compressed first and second bands certify the ordered labels of
the very same paint function on which the physical capacity gate acts. -/
def actual_paint_run_receipt (paint : ℕ → ℕ) (k d q g : ℕ) (hd : d≤k)
    (x y : List (Bool × ℕ))
    (hx : expandBits x=bandFlags (flagsSeenBy paint 0 g) d k)
    (hy : expandBits y=bandFlags (flagsSeenBy paint k g) d q)
    (hxx : admissibleBlocks d 0 x) (hyy : admissibleBlocks d 0 y) :
    ActualRunReceipt (fun v : Fin (k+q) => PrefixAudit.rawWeight paint k d g v.val) where
  data := ticketRuns d false 0 0 x ++ ticketRuns d false 0 0 y
  actual := by
    rw [raw_physical_ticket_list paint k d q g hd, ← hx, ← hy,
      ticketEach_eq_expandRuns d false x 0 0 hxx, ticketEach_eq_expandRuns d false y 0 0 hyy]
    simp [expandRuns]

#print axioms actual_paint_run_receipt
end RectangularH3.Centered
