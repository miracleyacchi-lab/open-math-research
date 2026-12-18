import SplitReceiverExport175
import SixOneCommonSurj140
import SplitR13JointRank184
import SplitR13BankPhysical184
import SplitR13DonorFrames184
import SplitR13UnitBind184
import SplitR13ThirdPhysical184
import SplitR13Frames184

namespace RectangularH3.SmallWide.Split184
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.Packet.Star
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split159.Pilot RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split166
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split169
open RectangularH3.FirstAxes.SixOne
open RectangularH3.SmallWide.Split174 RectangularH3.SmallWide.Split175
noncomputable section

def r13MixedSource (D : R13Frame) (E11 : R13E11) (x : Params → ℂ) :
    R13Seat → Fin 26 → Coords 66 :=
  Sum.elim (fun i j => midRaw x (r13Block.labels i j))
    (fun i => r13PhysicalMid E11 (r13Frames D) x (r13NestedSlots i))

theorem r13_source_origin (D : R13Frame) (E11 : R13E11)
    (h1 : R13Free11 E11) (x : Params → ℂ) (q : ThirdParams → ℂ)
    (hF : ∀ g, QuotientSplit (labels (midRaw x) (lab roster g)) (Hc (r13Frames D) x g))
    (hP : ∀ i (j : Pick i),
      (((labels (midRaw x) (lab roster i))*Hc (r13Frames D) x (next i)).submatrix j id).det≠0)
    (s : R13Seat) (j : Fin 26) :
    box (axis (13 : Fin 15)) (r13MixedSource D E11 x s j) (commonThirdRaw q (r13JointLabel s j)) ∈
      sameRaw roster next address (midRaw x) (commonThirdRaw q) := by
  rcases s with s|s
  · exact r13_unit_origin_on_full_table (r13Frames D) x (commonThirdRaw q) hF hP s j
  · change box (axis (13 : Fin 15))
      (r13PhysicalMid E11 (r13Frames D) x (r13NestedSlots s) j)
      (commonThirdRaw q (r13Third (r13NestedSlots s) j)) ∈
        sameRaw roster next address (midRaw x) (commonThirdRaw q)
    rw [r13_third_eq_physical]
    exact r13_physical_origin (r13Frames D) x (commonThirdRaw q) hF hP E11 h1 (r13NestedSlots s) j

theorem r13_source_projection (D : R13Frame) (E11 : R13E11) (x : Params → ℂ)
    (s : R13Seat) (j : Fin 26) :
    vecMul (r13MixedSource D E11 x s j) (Hc (r13Frames D) x 13) =
       ((r13AllMiddle D (r13FixedS D) (r13FixedE E11) s).map (eval x)).col j := by
  rcases s with s|s
  · have he : Hc (r13Frames D) x 13 =
        (polyHead (b:=66) (s:=40) D (markRows own13)).map (eval x) := by
      exact congrArg (fun T : R13Frame =>
        (polyHead (b:=66) (s:=40) T (markRows own13)).map (eval x)) (r13_frames_thirteen D)
    rw [he]
    exact (unitPoly_col r13Block D s x j).symm
  · rw [common_Hc_eval, r13_frames_thirteen]
    exact r13_nested_physical_eval D E11 x s j

theorem receiver13_single_guard (D : R13Frame) (T : ThirdFrame 13) :
    ∃ (E11 : R13E11),
      ReceiverExport 13 T (r13AllMiddle D (r13FixedS D) (r13FixedE E11)) r13JointLabel := by
  obtain ⟨E11,h1⟩ := r13_donor_frames
  obtain ⟨x,q,hxq⟩ := r13_joint_local D (r13FixedS D) (r13FixedE E11) (r13_fixed_disj D) T
  exact ⟨E11,common_receiver_export 13 (r13Frames D) T
    (r13AllMiddle D (r13FixedS D) (r13FixedE E11)) r13JointLabel (r13MixedSource D E11)
    ⟨Sum.elim x q,hxq⟩ (r13_source_origin D E11 h1) (r13_source_projection D E11)⟩

#print axioms receiver13_single_guard
end
end RectangularH3.SmallWide.Split184
