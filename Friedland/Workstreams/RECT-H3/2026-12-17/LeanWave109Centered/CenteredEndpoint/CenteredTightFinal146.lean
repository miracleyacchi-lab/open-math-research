import CenteredTightErase143
import CenteredTightCheckGroup0145
import CenteredTightCheckGroup1145
import CenteredTightCheckGroup2145
import CenteredTightCheckGroup3145
import CenteredTightCheckGroup4145

namespace RectangularH3.Centered.Tight
open Packet Bank

theorem loads_receipt (g : A) : (book g).receipt = true := by
  rw [check_eq]
  have hg := g.isLt
  have hh : g.val = 0 ∨ g.val = 1 ∨ g.val = 2 ∨ g.val = 3 ∨ g.val = 4 ∨ g.val = 5 ∨ g.val = 6 ∨ g.val = 7 ∨ g.val = 8 ∨ g.val = 9 ∨ g.val = 10 ∨ g.val = 11 ∨ g.val = 12 ∨ g.val = 13 ∨ g.val = 14 ∨ g.val = 15 ∨ g.val = 16 ∨ g.val = 17 ∨ g.val = 18 ∨ g.val = 19 ∨ g.val = 20 ∨ g.val = 21 ∨ g.val = 22 ∨ g.val = 23 ∨ g.val = 24 := by omega
  rcases hh with hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk
  · rw [hk]; exact CenteredTightRaw.r0
  · rw [hk]; exact CenteredTightRaw.r1
  · rw [hk]; exact CenteredTightRaw.r2
  · rw [hk]; exact CenteredTightRaw.r3
  · rw [hk]; exact CenteredTightRaw.r4
  · rw [hk]; exact CenteredTightRaw.r5
  · rw [hk]; exact CenteredTightRaw.r6
  · rw [hk]; exact CenteredTightRaw.r7
  · rw [hk]; exact CenteredTightRaw.r8
  · rw [hk]; exact CenteredTightRaw.r9
  · rw [hk]; exact CenteredTightRaw.r10
  · rw [hk]; exact CenteredTightRaw.r11
  · rw [hk]; exact CenteredTightRaw.r12
  · rw [hk]; exact CenteredTightRaw.r13
  · rw [hk]; exact CenteredTightRaw.r14
  · rw [hk]; exact CenteredTightRaw.r15
  · rw [hk]; exact CenteredTightRaw.r16
  · rw [hk]; exact CenteredTightRaw.r17
  · rw [hk]; exact CenteredTightRaw.r18
  · rw [hk]; exact CenteredTightRaw.r19
  · rw [hk]; exact CenteredTightRaw.r20
  · rw [hk]; exact CenteredTightRaw.r21
  · rw [hk]; exact CenteredTightRaw.r22
  · rw [hk]; exact CenteredTightRaw.r23
  · rw [hk]; exact CenteredTightRaw.r24

/-- The exact critical-rank grid for the tight paired case of CENTERED.
The ∃ witness precedes every target tensor, as in the official statement. -/
theorem centered_25_25_89 : GridSpan 25 25 89 (expected 25 25 89) := by
  change GridSpan 25 25 89 407
  exact grid_of_slot_books bank (fun g => (book g).instructions)
    (fun g => (book g).from_receipt (loads_receipt g))

#print axioms loads_receipt
#print axioms centered_25_25_89
end RectangularH3.Centered.Tight
