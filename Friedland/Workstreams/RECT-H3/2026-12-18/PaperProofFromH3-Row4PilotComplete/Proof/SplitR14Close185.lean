import SplitReceiverExport175
import SixOneCommonSurj140
import SplitR14JointRank185
import SplitR14BankPhysical185
import SplitR14DonorFrames185
import SplitR14UnitBind185
import SplitR14ThirdPhysical185
import SplitR14Frames185

namespace RectangularH3.SmallWide.Split185
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.Packet.Star
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split159.Pilot RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split166
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split169
open RectangularH3.FirstAxes.SixOne
open RectangularH3.SmallWide.Split174 RectangularH3.SmallWide.Split175
noncomputable section

def r14MixedSource (D : R14Frame) (E11 : R14E11) (E12 : R14E12) (x : Params → ℂ) :
    R14Seat → Fin 26 → Coords 66 :=
  Sum.elim (fun i j => midRaw x (r14Block.labels i j))
    (fun i => r14PhysicalMid E11 E12 (r14Frames D) x (r14NestedSlots i))

theorem r14_source_origin (D : R14Frame) (E11 : R14E11) (E12 : R14E12)
    (h0 : R14Free11 E11) (h1 : R14Free12 E12) (x : Params → ℂ) (q : ThirdParams → ℂ)
    (hF : ∀ g, QuotientSplit (labels (midRaw x) (lab roster g)) (Hc (r14Frames D) x g))
    (hP : ∀ i (j : Pick i),
      (((labels (midRaw x) (lab roster i))*Hc (r14Frames D) x (next i)).submatrix j id).det≠0)
    (s : R14Seat) (j : Fin 26) :
    box (axis (14 : Fin 15)) (r14MixedSource D E11 E12 x s j) (commonThirdRaw q (r14JointLabel s j)) ∈
      sameRaw roster next address (midRaw x) (commonThirdRaw q) := by
  rcases s with s|s
  · exact r14_unit_origin_on_full_table (r14Frames D) x (commonThirdRaw q) hF hP s j
  · change box (axis (14 : Fin 15))
      (r14PhysicalMid E11 E12 (r14Frames D) x (r14NestedSlots s) j)
      (commonThirdRaw q (r14Third (r14NestedSlots s) j)) ∈
        sameRaw roster next address (midRaw x) (commonThirdRaw q)
    rw [r14_third_eq_physical]
    exact r14_physical_origin (r14Frames D) x (commonThirdRaw q) hF hP E11 E12 h0 h1 (r14NestedSlots s) j

theorem r14_source_projection (D : R14Frame) (E11 : R14E11) (E12 : R14E12) (x : Params → ℂ)
    (s : R14Seat) (j : Fin 26) :
    vecMul (r14MixedSource D E11 E12 x s j) (Hc (r14Frames D) x 14) =
       ((r14AllMiddle D (r14FixedS D) (r14FixedE E11 E12) s).map (eval x)).col j := by
  rcases s with s|s
  · have he : Hc (r14Frames D) x 14 =
        (polyHead (b:=66) (s:=40) D (markRows own14)).map (eval x) := by
      exact congrArg (fun T : R14Frame =>
        (polyHead (b:=66) (s:=40) T (markRows own14)).map (eval x)) (r14_frames_fourteen D)
    rw [he]
    exact (unitPoly_col r14Block D s x j).symm
  · rw [common_Hc_eval, r14_frames_fourteen]
    exact r14_nested_physical_eval D E11 E12 x s j

theorem receiver14_single_guard (D : R14Frame) (T : ThirdFrame 14) :
    ∃ (E11 : R14E11) (E12 : R14E12),
      ReceiverExport 14 T (r14AllMiddle D (r14FixedS D) (r14FixedE E11 E12)) r14JointLabel := by
  obtain ⟨E11,E12,h1,h2⟩ := r14_donor_frames
  obtain ⟨x,q,hxq⟩ := r14_joint_local D (r14FixedS D) (r14FixedE E11 E12) (r14_fixed_disj D) T
  exact ⟨E11,E12,common_receiver_export 14 (r14Frames D) T
    (r14AllMiddle D (r14FixedS D) (r14FixedE E11 E12)) r14JointLabel (r14MixedSource D E11 E12)
    ⟨Sum.elim x q,hxq⟩ (r14_source_origin D E11 E12 h1 h2) (r14_source_projection D E11 E12)⟩

#print axioms receiver14_single_guard
end
end RectangularH3.SmallWide.Split185
