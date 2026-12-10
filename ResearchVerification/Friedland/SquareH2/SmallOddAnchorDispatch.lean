import ResearchVerification.Friedland.SquareH2.SquareH2Endpoint
import ResearchVerification.Friedland.UniversalSquareGrowth

/-! Exact finite seed dispatch for the retained 9-, 11- and 13-slice
paper proofs. The geometric certificates are explicit inputs, not
asserted by this arithmetic reduction. -/

namespace ResearchVerification.Friedland.SquareH2.SmallOddAnchorDispatch

open SquareWidthAnchors
open scoped Nat

def widths9 : List ℕ := [9,10,11,12,15,18,21,28,41,70,217]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem anchor_list_9 : ∀ w : Fin 452,
    9 ≤ w.val → (w.val < 11 ∨ expected 9 w.val < expected 9 (w.val-2)+9) →
    w.val ∈ widths9 := by
  decide +kernel

def widths11 : List ℕ := [11,12,15,16,17,20,23,26,31,36,45,60,85,144,441]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem anchor_list_11 : ∀ w : Fin 904,
    11 ≤ w.val → (w.val < 13 ∨ expected 11 w.val < expected 11 (w.val-2)+11) →
    w.val ∈ widths11 := by
  decide +kernel

def widths13 : List ℕ := [13,14,15,16,17,18,19,20,23,24,27,30,33,36,41,48,55,66,83,108,153,258,781]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem anchor_list_13 : ∀ w : Fin 1588,
    13 ≤ w.val → (w.val < 15 ∨ expected 13 w.val < expected 13 (w.val-2)+13) →
    w.val ∈ widths13 := by
  decide +kernel

/-- Exactly 49 previously identified finite geometric obligations. -/
def Seeds : Prop :=
  (∀ m : ℕ, m ∈ widths9 → BoundedSquare 9 m) ∧
  (∀ m : ℕ, m ∈ widths11 → BoundedSquare 11 m) ∧
  (∀ m : ℕ, m ∈ widths13 → BoundedSquare 13 m)

theorem small_of_seeds (h : Seeds) : SquareH2Endpoint.SmallOdd := by
  intro a m ha hm
  rcases h with ⟨h9,h11,h13⟩
  rcases ha with rfl | rfl | rfl
  · exact all_widths_of_anchors 9 (by decide) (BoundedSquare 9)
      (fun w hw hcap => h9 w (anchor_list_9 ⟨w,by omega⟩ hw.1 hw.2))
      (fun w hw he hb => UniversalSquareGrowth.odd_width_step 4 w (by decide) hw he hb)
      m hm
  · exact all_widths_of_anchors 11 (by decide) (BoundedSquare 11)
      (fun w hw hcap => h11 w (anchor_list_11 ⟨w,by omega⟩ hw.1 hw.2))
      (fun w hw he hb => UniversalSquareGrowth.odd_width_step 5 w (by decide) hw he hb)
      m hm
  · exact all_widths_of_anchors 13 (by decide) (BoundedSquare 13)
      (fun w hw hcap => h13 w (anchor_list_13 ⟨w,by omega⟩ hw.1 hw.2))
      (fun w hw he hb => UniversalSquareGrowth.odd_width_step 6 w (by decide) hw he hb)
      m hm

/-- Preserve the exact H2 quantifiers and expose only the finite
small-odd inputs in place of the previous all-width input. -/
theorem exact_of_seeds (hs : Seeds)
    (he : OddFiniteIntegration.LiteralExceptions)
    (hf : SquareH2Endpoint.OddFar) (hn : SquareH2Endpoint.OddNear) :
    H2AnchorEquivalence.H2Exact :=
  SquareH2Endpoint.exact_of_remaining (small_of_seeds hs) he hf hn

#print axioms anchor_list_9
#print axioms anchor_list_11
#print axioms anchor_list_13
#print axioms small_of_seeds
#print axioms exact_of_seeds

end ResearchVerification.Friedland.SquareH2.SmallOddAnchorDispatch
