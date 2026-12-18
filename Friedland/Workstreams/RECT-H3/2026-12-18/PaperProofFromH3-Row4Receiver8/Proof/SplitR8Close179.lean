import SplitReceiverExport175
import SixOneCommonSurj140
import SplitR8JointRank179
import SplitR8BankPhysical179
import SplitR8DonorFrames179
import SplitR8UnitBind179
import SplitR8ThirdPhysical179
import SplitR8Frames179

namespace RectangularH3.SmallWide.Split179
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.Packet.Star
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split159.Pilot RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split166
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split169
open RectangularH3.FirstAxes.SixOne
open RectangularH3.SmallWide.Split174 RectangularH3.SmallWide.Split175
noncomputable section

def r8MixedSource (D : R8Frame) (E5 : R8E5) (E6 : R8E6) (x : Params → ℂ) :
    R8Seat → Fin 27 → Coords 66 :=
  Sum.elim (fun i j => midRaw x (r8Block.labels i j))
    (fun i => r8PhysicalMid E5 E6 (r8Frames D) x (r8NestedSlots i))

theorem r8_source_origin (D : R8Frame) (E5 : R8E5) (E6 : R8E6)
    (h0 : R8Free5 E5) (h1 : R8Free6 E6) (x : Params → ℂ) (q : ThirdParams → ℂ)
    (hF : ∀ g, QuotientSplit (labels (midRaw x) (lab roster g)) (Hc (r8Frames D) x g))
    (hP : ∀ i (j : Pick i),
      (((labels (midRaw x) (lab roster i))*Hc (r8Frames D) x (next i)).submatrix j id).det≠0)
    (s : R8Seat) (j : Fin 27) :
    box (axis (8 : Fin 15)) (r8MixedSource D E5 E6 x s j) (commonThirdRaw q (r8JointLabel s j)) ∈
      sameRaw roster next address (midRaw x) (commonThirdRaw q) := by
  rcases s with s|s
  · exact r8_unit_origin_on_full_table (r8Frames D) x (commonThirdRaw q) hF hP s j
  · change box (axis (8 : Fin 15))
      (r8PhysicalMid E5 E6 (r8Frames D) x (r8NestedSlots s) j)
      (commonThirdRaw q (r8Third (r8NestedSlots s) j)) ∈
        sameRaw roster next address (midRaw x) (commonThirdRaw q)
    rw [r8_third_eq_physical]
    exact r8_physical_origin (r8Frames D) x (commonThirdRaw q) hF hP E5 E6 h0 h1 (r8NestedSlots s) j

theorem r8_source_projection (D : R8Frame) (E5 : R8E5) (E6 : R8E6) (x : Params → ℂ)
    (s : R8Seat) (j : Fin 27) :
    vecMul (r8MixedSource D E5 E6 x s j) (Hc (r8Frames D) x 8) =
       ((r8AllMiddle D (r8FixedS D) (r8FixedE E5 E6) s).map (eval x)).col j := by
  rcases s with s|s
  · have he : Hc (r8Frames D) x 8 =
        (polyHead (b:=66) (s:=39) D (markRows own8)).map (eval x) := by
      exact congrArg (fun T : R8Frame =>
        (polyHead (b:=66) (s:=39) T (markRows own8)).map (eval x)) (r8_frames_eight D)
    rw [he]
    exact (unitPoly_col r8Block D s x j).symm
  · rw [common_Hc_eval, r8_frames_eight]
    exact r8_nested_physical_eval D E5 E6 x s j

theorem receiver8_single_guard (D : R8Frame) (T : ThirdFrame 8) :
    ∃ (E5 : R8E5) (E6 : R8E6),
      ReceiverExport 8 T (r8AllMiddle D (r8FixedS D) (r8FixedE E5 E6)) r8JointLabel := by
  obtain ⟨E5,E6,h1,h2⟩ := r8_donor_frames
  obtain ⟨x,q,hxq⟩ := r8_joint_local D (r8FixedS D) (r8FixedE E5 E6) (r8_fixed_disj D) T
  exact ⟨E5,E6,common_receiver_export 8 (r8Frames D) T
    (r8AllMiddle D (r8FixedS D) (r8FixedE E5 E6)) r8JointLabel (r8MixedSource D E5 E6)
    ⟨Sum.elim x q,hxq⟩ (r8_source_origin D E5 E6 h1 h2) (r8_source_projection D E5 E6)⟩

theorem receiver8_full_slice :
    ∃ y : ListOf 593 66, ∃ z : ListOf 593 118, ∀ u : Ambient 15 66 118,
      (∀ t : Fin 15 × Fin 66 × Fin 118,t.1≠8 → u t=0) →
      u ∈ sameRaw roster next address y z := by
  obtain ⟨_,_,h⟩ := receiver8_single_guard finSumFinEquiv finSumFinEquiv
  exact common_slice_of_export h

#print axioms receiver8_full_slice
#print axioms receiver8_single_guard
end
end RectangularH3.SmallWide.Split179
