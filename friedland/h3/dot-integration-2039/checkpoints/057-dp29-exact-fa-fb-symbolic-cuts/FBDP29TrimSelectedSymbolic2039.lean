import SelectedActualDP29Core2039

/- Exact source-only candidate: reuse the already-proven general
   DP29.fastGrid checker for the FB leaf of official1275 only.
   No new assumptions and no arithmetic coverage claim.
   In particular do NOT use the historical 24-axis packed Paid layout. -/

namespace RectangularH3.Reduction980
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000

/-- The literal general positive checker, with its exact axis and shift
    conditions recorded explicitly. -/
def paidFB_DP29 (a b c : ℕ) : Prop :=
  13 ≤ a ∧ ∃ k w : ℕ, 2 ≤ k ∧ k ≤ 4 ∧
    RectangularH3.V24Central.DP29.fast a b c k w = true

theorem useFB_DP29 {a b c : ℕ} (hit : paidFB_DP29 a b c) :
    RectangularH3.GridSpan a b c (RectangularH3.expected a b c) := by
  obtain ⟨_,k,w,_,_,h⟩ := hit
  exact RectangularH3.V24Central.DP29.fastGrid h

theorem validFB_DP29 : RectangularH3.Reduction980.valid1160 paidFB_DP29 := by
  intro a b c _st _edge h
  exact useFB_DP29 h

/-- A new exact proof cut only on the FB leaf. The old FA leaf is unchanged. -/
theorem trimFB1275_DP29 :
    RectangularH3.Backwards107.YearEnd.Box193 (RectangularH3.Reduction980.box1160 RectangularH3.Reduction980.done1275 (RectangularH3.Reduction980.box1160 RectangularH3.Reduction980.done1161 RectangularH3.Reduction980.pendingFB)) ↔
      RectangularH3.Backwards107.YearEnd.Box193 (RectangularH3.Reduction980.box1160 paidFB_DP29 (RectangularH3.Reduction980.box1160 RectangularH3.Reduction980.done1275 (RectangularH3.Reduction980.box1160 RectangularH3.Reduction980.done1161 RectangularH3.Reduction980.pendingFB))) :=
  RectangularH3.Reduction980.trim1160 _ _ validFB_DP29

theorem trimFinite1275_DP29 :
    RectangularH3.Reduction980.finite1275 ↔
      RectangularH3.Backwards107.YearEnd.Box193 (RectangularH3.Reduction980.box1160 RectangularH3.Reduction980.done1275 (RectangularH3.Reduction980.box1160 RectangularH3.Reduction980.done1161 RectangularH3.Reduction980.pendingFA)) ∧
      RectangularH3.Backwards107.YearEnd.Box193 (RectangularH3.Reduction980.box1160 paidFB_DP29 (RectangularH3.Reduction980.box1160 RectangularH3.Reduction980.done1275 (RectangularH3.Reduction980.box1160 RectangularH3.Reduction980.done1161 RectangularH3.Reduction980.pendingFB))) := by
  unfold RectangularH3.Reduction980.finite1275
  exact and_congr Iff.rfl trimFB1275_DP29


#print axioms useFB_DP29
#print axioms validFB_DP29
#print axioms trimFB1275_DP29
#print axioms trimFinite1275_DP29
end RectangularH3.Reduction980
