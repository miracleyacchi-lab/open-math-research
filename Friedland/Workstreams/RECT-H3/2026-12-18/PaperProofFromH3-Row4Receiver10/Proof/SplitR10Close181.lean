import SplitReceiverExport175
import SixOneCommonSurj140
import SplitR10JointRank181
import SplitR10BankPhysical181
import SplitR10DonorFrames181
import SplitR10UnitBind181
import SplitR10ThirdPhysical181
import SplitR10Frames181

namespace RectangularH3.SmallWide.Split181
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.Packet.Star
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split159.Pilot RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split166
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split169
open RectangularH3.FirstAxes.SixOne
open RectangularH3.SmallWide.Split174 RectangularH3.SmallWide.Split175
noncomputable section

def r10MixedSource (D : R10Frame) (E7 : R10E7) (E8 : R10E8) (x : Params → ℂ) :
    R10Seat → Fin 27 → Coords 66 :=
  Sum.elim (fun i j => midRaw x (r10Block.labels i j))
    (fun i => r10PhysicalMid E7 E8 (r10Frames D) x (r10NestedSlots i))

theorem r10_source_origin (D : R10Frame) (E7 : R10E7) (E8 : R10E8)
    (h0 : R10Free7 E7) (h1 : R10Free8 E8) (x : Params → ℂ) (q : ThirdParams → ℂ)
    (hF : ∀ g, QuotientSplit (labels (midRaw x) (lab roster g)) (Hc (r10Frames D) x g))
    (hP : ∀ i (j : Pick i),
      (((labels (midRaw x) (lab roster i))*Hc (r10Frames D) x (next i)).submatrix j id).det≠0)
    (s : R10Seat) (j : Fin 27) :
    box (axis (10 : Fin 15)) (r10MixedSource D E7 E8 x s j) (commonThirdRaw q (r10JointLabel s j)) ∈
      sameRaw roster next address (midRaw x) (commonThirdRaw q) := by
  rcases s with s|s
  · exact r10_unit_origin_on_full_table (r10Frames D) x (commonThirdRaw q) hF hP s j
  · change box (axis (10 : Fin 15))
      (r10PhysicalMid E7 E8 (r10Frames D) x (r10NestedSlots s) j)
      (commonThirdRaw q (r10Third (r10NestedSlots s) j)) ∈
        sameRaw roster next address (midRaw x) (commonThirdRaw q)
    rw [r10_third_eq_physical]
    exact r10_physical_origin (r10Frames D) x (commonThirdRaw q) hF hP E7 E8 h0 h1 (r10NestedSlots s) j

theorem r10_source_projection (D : R10Frame) (E7 : R10E7) (E8 : R10E8) (x : Params → ℂ)
    (s : R10Seat) (j : Fin 27) :
    vecMul (r10MixedSource D E7 E8 x s j) (Hc (r10Frames D) x 10) =
       ((r10AllMiddle D (r10FixedS D) (r10FixedE E7 E8) s).map (eval x)).col j := by
  rcases s with s|s
  · have he : Hc (r10Frames D) x 10 =
        (polyHead (b:=66) (s:=39) D (markRows own10)).map (eval x) := by
      exact congrArg (fun T : R10Frame =>
        (polyHead (b:=66) (s:=39) T (markRows own10)).map (eval x)) (r10_frames_ten D)
    rw [he]
    exact (unitPoly_col r10Block D s x j).symm
  · rw [common_Hc_eval, r10_frames_ten]
    exact r10_nested_physical_eval D E7 E8 x s j

theorem receiver10_single_guard (D : R10Frame) (T : ThirdFrame 10) :
    ∃ (E7 : R10E7) (E8 : R10E8),
      ReceiverExport 10 T (r10AllMiddle D (r10FixedS D) (r10FixedE E7 E8)) r10JointLabel := by
  obtain ⟨E7,E8,h1,h2⟩ := r10_donor_frames
  obtain ⟨x,q,hxq⟩ := r10_joint_local D (r10FixedS D) (r10FixedE E7 E8) (r10_fixed_disj D) T
  exact ⟨E7,E8,common_receiver_export 10 (r10Frames D) T
    (r10AllMiddle D (r10FixedS D) (r10FixedE E7 E8)) r10JointLabel (r10MixedSource D E7 E8)
    ⟨Sum.elim x q,hxq⟩ (r10_source_origin D E7 E8 h1 h2) (r10_source_projection D E7 E8)⟩

#print axioms receiver10_single_guard
end
end RectangularH3.SmallWide.Split181
