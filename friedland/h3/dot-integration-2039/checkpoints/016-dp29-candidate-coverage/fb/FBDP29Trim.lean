import DPSound29
import BoxAA1275

/- Exact source-only candidate: reuse the already-proven general
   DP29.fastGrid checker for the FB leaf of official1275 only.
   No new assumptions and no arithmetic coverage claim.
   In particular do NOT use the historical 24-axis packed Paid layout. -/

open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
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
    GridSpan a b c (expected a b c) := by
  obtain ⟨_,k,w,_,_,h⟩ := hit
  exact RectangularH3.V24Central.DP29.fastGrid h

theorem validFB_DP29 : valid1160 paidFB_DP29 := by
  intro a b c _st _edge h
  exact useFB_DP29 h

/-- A new exact proof cut only on the FB leaf. The old FA leaf is unchanged. -/
theorem trimFB1275_DP29 :
    Box193 (box1160 done1275 (box1160 done1161 pendingFB)) ↔
      Box193 (box1160 paidFB_DP29 (box1160 done1275 (box1160 done1161 pendingFB))) :=
  trim1160 _ _ validFB_DP29

theorem trimFinite1275_DP29 :
    finite1275 ↔
      Box193 (box1160 done1275 (box1160 done1161 pendingFA)) ∧
      Box193 (box1160 paidFB_DP29 (box1160 done1275 (box1160 done1161 pendingFB))) := by
  unfold finite1275
  exact and_congr Iff.rfl trimFB1275_DP29

/-- Representative positives from the independently screened scalar
    candidate superset only. These exact points do not assert true
    residual membership. -/
theorem DP29_FB_point25_25_88 : GridSpan 25 25 88 405 := by
  have hit : paidFB_DP29 25 25 88 := by
    refine ⟨by decide +kernel,3,0x1301c0440e0000260380881c00004c070110380000980e0220700001301c0440e000,
      by decide +kernel,by decide +kernel,by decide +kernel⟩
  have h := useFB_DP29 hit
  have eq : expected 25 25 88 = 405 := by decide +kernel
  rw [eq] at h
  exact h

theorem DP29_FB_point39_77_164 : GridSpan 39 77 164 1772 := by
  have hit : paidFB_DP29 39 77 164 := by
    refine ⟨by decide +kernel,2,0x58200590360d0000190000640b0400b206c1a000032058200590360d0000190000640b0400b206c1a000032058200590360d000019,
      by decide +kernel,by decide +kernel,by decide +kernel⟩
  have h := useFB_DP29 hit
  have eq : expected 39 77 164 = 1772 := by decide +kernel
  rw [eq] at h
  exact h

theorem DP29_FB_point47_187_250 : GridSpan 47 187 250 4559 := by
  have hit : paidFB_DP29 47 187 250 := by
    refine ⟨by decide +kernel,2,0,by decide +kernel,by decide +kernel,by decide +kernel⟩
  have h := useFB_DP29 hit
  have eq : expected 47 187 250 = 4559 := by decide +kernel
  rw [eq] at h
  exact h

#print axioms useFB_DP29
#print axioms validFB_DP29
#print axioms trimFB1275_DP29
#print axioms trimFinite1275_DP29
#print axioms DP29_FB_point25_25_88
#print axioms DP29_FB_point39_77_164
#print axioms DP29_FB_point47_187_250

end RectangularH3.Reduction980
