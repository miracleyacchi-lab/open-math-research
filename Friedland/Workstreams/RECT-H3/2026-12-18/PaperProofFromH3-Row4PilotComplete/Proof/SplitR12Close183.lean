import SplitReceiverExport175
import SixOneCommonSurj140
import SplitR12JointRank183
import SplitR12BankPhysical183
import SplitR12DonorFrames183
import SplitR12UnitBind183
import SplitR12ThirdPhysical183
import SplitR12Frames183

namespace RectangularH3.SmallWide.Split183
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.Packet.Star
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split159.Pilot RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split166
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split169
open RectangularH3.FirstAxes.SixOne
open RectangularH3.SmallWide.Split174 RectangularH3.SmallWide.Split175
noncomputable section

def r12MixedSource (D : R12Frame) (E9 : R12E9) (E10 : R12E10) (x : Params → ℂ) :
    R12Seat → Fin 27 → Coords 66 :=
  Sum.elim (fun i j => midRaw x (r12Block.labels i j))
    (fun i => r12PhysicalMid E9 E10 (r12Frames D) x (r12NestedSlots i))

theorem r12_source_origin (D : R12Frame) (E9 : R12E9) (E10 : R12E10)
    (h0 : R12Free9 E9) (h1 : R12Free10 E10) (x : Params → ℂ) (q : ThirdParams → ℂ)
    (hF : ∀ g, QuotientSplit (labels (midRaw x) (lab roster g)) (Hc (r12Frames D) x g))
    (hP : ∀ i (j : Pick i),
      (((labels (midRaw x) (lab roster i))*Hc (r12Frames D) x (next i)).submatrix j id).det≠0)
    (s : R12Seat) (j : Fin 27) :
    box (axis (12 : Fin 15)) (r12MixedSource D E9 E10 x s j) (commonThirdRaw q (r12JointLabel s j)) ∈
      sameRaw roster next address (midRaw x) (commonThirdRaw q) := by
  rcases s with s|s
  · exact r12_unit_origin_on_full_table (r12Frames D) x (commonThirdRaw q) hF hP s j
  · change box (axis (12 : Fin 15))
      (r12PhysicalMid E9 E10 (r12Frames D) x (r12NestedSlots s) j)
      (commonThirdRaw q (r12Third (r12NestedSlots s) j)) ∈
        sameRaw roster next address (midRaw x) (commonThirdRaw q)
    rw [r12_third_eq_physical]
    exact r12_physical_origin (r12Frames D) x (commonThirdRaw q) hF hP E9 E10 h0 h1 (r12NestedSlots s) j

theorem r12_source_projection (D : R12Frame) (E9 : R12E9) (E10 : R12E10) (x : Params → ℂ)
    (s : R12Seat) (j : Fin 27) :
    vecMul (r12MixedSource D E9 E10 x s j) (Hc (r12Frames D) x 12) =
       ((r12AllMiddle D (r12FixedS D) (r12FixedE E9 E10) s).map (eval x)).col j := by
  rcases s with s|s
  · have he : Hc (r12Frames D) x 12 =
        (polyHead (b:=66) (s:=39) D (markRows own12)).map (eval x) := by
      exact congrArg (fun T : R12Frame =>
        (polyHead (b:=66) (s:=39) T (markRows own12)).map (eval x)) (r12_frames_twelve D)
    rw [he]
    exact (unitPoly_col r12Block D s x j).symm
  · rw [common_Hc_eval, r12_frames_twelve]
    exact r12_nested_physical_eval D E9 E10 x s j

theorem receiver12_single_guard (D : R12Frame) (T : ThirdFrame 12) :
    ∃ (E9 : R12E9) (E10 : R12E10),
      ReceiverExport 12 T (r12AllMiddle D (r12FixedS D) (r12FixedE E9 E10)) r12JointLabel := by
  obtain ⟨E9,E10,h1,h2⟩ := r12_donor_frames
  obtain ⟨x,q,hxq⟩ := r12_joint_local D (r12FixedS D) (r12FixedE E9 E10) (r12_fixed_disj D) T
  exact ⟨E9,E10,common_receiver_export 12 (r12Frames D) T
    (r12AllMiddle D (r12FixedS D) (r12FixedE E9 E10)) r12JointLabel (r12MixedSource D E9 E10)
    ⟨Sum.elim x q,hxq⟩ (r12_source_origin D E9 E10 h1 h2) (r12_source_projection D E9 E10)⟩

#print axioms receiver12_single_guard
end
end RectangularH3.SmallWide.Split183
