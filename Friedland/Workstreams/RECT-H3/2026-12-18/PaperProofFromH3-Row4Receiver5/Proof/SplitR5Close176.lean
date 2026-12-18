import SplitReceiverExport175
import SixOneCommonSurj140
import SplitR5JointRank176
import SplitR5BankPhysical176
import SplitR5DonorFrames176
import SplitR5UnitBind176
import SplitR5ThirdPhysical176
import SplitR5Frames176

namespace RectangularH3.SmallWide.Split176
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.Packet.Star
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split159.Pilot RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split166
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split169
open RectangularH3.FirstAxes.SixOne
open RectangularH3.SmallWide.Split174 RectangularH3.SmallWide.Split175
noncomputable section

def r5MixedSource (D : R5Frame) (E2 : R5E2) (E3 : R5E3) (x : Params → ℂ) :
    R5Seat → Fin 26 → Coords 66 :=
  Sum.elim (fun i j => midRaw x (r5Block.labels i j))
    (fun i => r5PhysicalMid E2 E3 (r5Frames D) x (r5NestedSlots i))

theorem r5_source_origin (D : R5Frame) (E2 : R5E2) (E3 : R5E3)
    (h0 : R5Free2 E2) (h1 : R5Free3 E3) (x : Params → ℂ) (q : ThirdParams → ℂ)
    (hF : ∀ g, QuotientSplit (labels (midRaw x) (lab roster g)) (Hc (r5Frames D) x g))
    (hP : ∀ i (j : Pick i),
      (((labels (midRaw x) (lab roster i))*Hc (r5Frames D) x (next i)).submatrix j id).det≠0)
    (s : R5Seat) (j : Fin 26) :
    box (axis (5 : Fin 15)) (r5MixedSource D E2 E3 x s j) (commonThirdRaw q (r5JointLabel s j)) ∈
      sameRaw roster next address (midRaw x) (commonThirdRaw q) := by
  rcases s with s|s
  · exact r5_unit_origin_on_full_table (r5Frames D) x (commonThirdRaw q) hF hP s j
  · change box (axis (5 : Fin 15))
      (r5PhysicalMid E2 E3 (r5Frames D) x (r5NestedSlots s) j)
      (commonThirdRaw q (r5Third (r5NestedSlots s) j)) ∈
        sameRaw roster next address (midRaw x) (commonThirdRaw q)
    rw [r5_third_eq_physical]
    exact r5_physical_origin (r5Frames D) x (commonThirdRaw q) hF hP E2 E3 h0 h1 (r5NestedSlots s) j

theorem r5_source_projection (D : R5Frame) (E2 : R5E2) (E3 : R5E3) (x : Params → ℂ)
    (s : R5Seat) (j : Fin 26) :
    vecMul (r5MixedSource D E2 E3 x s j) (Hc (r5Frames D) x 5) =
       ((r5AllMiddle D (r5FixedS D) (r5FixedE E2 E3) s).map (eval x)).col j := by
  rcases s with s|s
  · have he : Hc (r5Frames D) x 5 =
        (polyHead (b:=66) (s:=40) D (markRows own5)).map (eval x) := by
      exact congrArg (fun T : R5Frame =>
        (polyHead (b:=66) (s:=40) T (markRows own5)).map (eval x)) (r5_frames_five D)
    rw [he]
    exact (unitPoly_col r5Block D s x j).symm
  · rw [common_Hc_eval, r5_frames_five]
    exact r5_nested_physical_eval D E2 E3 x s j

theorem receiver5_single_guard (D : R5Frame) (T : ThirdFrame 5) :
    ∃ (E2 : R5E2) (E3 : R5E3),
      ReceiverExport 5 T (r5AllMiddle D (r5FixedS D) (r5FixedE E2 E3)) r5JointLabel := by
  obtain ⟨E2,E3,h1,h2⟩ := r5_donor_frames
  obtain ⟨x,q,hxq⟩ := r5_joint_local D (r5FixedS D) (r5FixedE E2 E3) (r5_fixed_disj D) T
  exact ⟨E2,E3,common_receiver_export 5 (r5Frames D) T
    (r5AllMiddle D (r5FixedS D) (r5FixedE E2 E3)) r5JointLabel (r5MixedSource D E2 E3)
    ⟨Sum.elim x q,hxq⟩ (r5_source_origin D E2 E3 h1 h2) (r5_source_projection D E2 E3)⟩

theorem receiver5_full_slice :
    ∃ y : ListOf 593 66, ∃ z : ListOf 593 118, ∀ u : Ambient 15 66 118,
      (∀ t : Fin 15 × Fin 66 × Fin 118,t.1≠5 → u t=0) →
      u ∈ sameRaw roster next address y z := by
  obtain ⟨_,_,h⟩ := receiver5_single_guard finSumFinEquiv finSumFinEquiv
  exact common_slice_of_export h

#print axioms receiver5_full_slice
#print axioms receiver5_single_guard
end
end RectangularH3.SmallWide.Split176
