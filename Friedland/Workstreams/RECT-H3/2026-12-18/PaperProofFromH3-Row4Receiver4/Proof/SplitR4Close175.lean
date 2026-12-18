import SplitReceiverExport175
import SixOneCommonSurj140
import SplitR4JointRank175
import SplitR4BankPhysical175
import SplitR4DonorFrames175
import SplitR4UnitBind175
import SplitR4ThirdPhysical175
import SplitR4Frames175

namespace RectangularH3.SmallWide.Split175
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.Packet.Star
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split159.Pilot RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split166
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split169
open RectangularH3.FirstAxes.SixOne
open RectangularH3.SmallWide.Split174
noncomputable section

def r4MixedSource (D : R4Frame) (E1 : R4E1) (E2 : R4E2) (x : Params → ℂ) :
    R4Seat → Fin 27 → Coords 66 :=
  Sum.elim (fun i j => midRaw x (r4Block.labels i j))
    (fun i => r4PhysicalMid E1 E2 (r4Frames D) x (r4NestedSlots i))

theorem r4_source_origin (D : R4Frame) (E1 : R4E1) (E2 : R4E2)
    (h0 : R4Free1 E1) (h1 : R4Free2 E2) (x : Params → ℂ) (q : ThirdParams → ℂ)
    (hF : ∀ g, QuotientSplit (labels (midRaw x) (lab roster g)) (Hc (r4Frames D) x g))
    (hP : ∀ i (j : Pick i),
      (((labels (midRaw x) (lab roster i))*Hc (r4Frames D) x (next i)).submatrix j id).det≠0)
    (s : R4Seat) (j : Fin 27) :
    box (axis (4 : Fin 15)) (r4MixedSource D E1 E2 x s j) (commonThirdRaw q (r4JointLabel s j)) ∈
      sameRaw roster next address (midRaw x) (commonThirdRaw q) := by
  rcases s with s|s
  · exact r4_unit_origin_on_full_table (r4Frames D) x (commonThirdRaw q) hF hP s j
  · change box (axis (4 : Fin 15))
      (r4PhysicalMid E1 E2 (r4Frames D) x (r4NestedSlots s) j)
      (commonThirdRaw q (r4Third (r4NestedSlots s) j)) ∈
        sameRaw roster next address (midRaw x) (commonThirdRaw q)
    rw [r4_third_eq_physical]
    exact r4_physical_origin (r4Frames D) x (commonThirdRaw q) hF hP E1 E2 h0 h1 (r4NestedSlots s) j

theorem r4_source_projection (D : R4Frame) (E1 : R4E1) (E2 : R4E2) (x : Params → ℂ)
    (s : R4Seat) (j : Fin 27) :
    vecMul (r4MixedSource D E1 E2 x s j) (Hc (r4Frames D) x 4) =
       ((r4AllMiddle D (r4FixedS D) (r4FixedE E1 E2) s).map (eval x)).col j := by
  rcases s with s|s
  · have he : Hc (r4Frames D) x 4 =
        (polyHead (b:=66) (s:=39) D (markRows own4)).map (eval x) := by
      exact congrArg (fun T : R4Frame =>
        (polyHead (b:=66) (s:=39) T (markRows own4)).map (eval x)) (r4_frames_four D)
    rw [he]
    exact (unitPoly_col r4Block D s x j).symm
  · rw [common_Hc_eval, r4_frames_four]
    exact r4_nested_physical_eval D E1 E2 x s j

theorem receiver4_single_guard (D : R4Frame) (T : ThirdFrame 4) :
    ∃ (E1 : R4E1) (E2 : R4E2),
      ReceiverExport 4 T (r4AllMiddle D (r4FixedS D) (r4FixedE E1 E2)) r4JointLabel := by
  obtain ⟨E1,E2,h1,h2⟩ := r4_donor_frames
  obtain ⟨x,q,hxq⟩ := r4_joint_local D (r4FixedS D) (r4FixedE E1 E2) (r4_fixed_disj D) T
  exact ⟨E1,E2,common_receiver_export 4 (r4Frames D) T
    (r4AllMiddle D (r4FixedS D) (r4FixedE E1 E2)) r4JointLabel (r4MixedSource D E1 E2)
    ⟨Sum.elim x q,hxq⟩ (r4_source_origin D E1 E2 h1 h2) (r4_source_projection D E1 E2)⟩

theorem receiver4_full_slice :
    ∃ y : ListOf 593 66, ∃ z : ListOf 593 118, ∀ u : Ambient 15 66 118,
      (∀ t : Fin 15 × Fin 66 × Fin 118,t.1≠4 → u t=0) →
      u ∈ sameRaw roster next address y z := by
  obtain ⟨_,_,h⟩ := receiver4_single_guard finSumFinEquiv finSumFinEquiv
  exact common_slice_of_export h

#print axioms receiver4_full_slice
#print axioms receiver4_single_guard
end
end RectangularH3.SmallWide.Split175
