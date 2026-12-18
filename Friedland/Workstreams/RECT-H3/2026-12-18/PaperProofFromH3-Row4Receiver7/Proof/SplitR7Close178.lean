import SplitReceiverExport175
import SixOneCommonSurj140
import SplitR7JointRank178
import SplitR7BankPhysical178
import SplitR7DonorFrames178
import SplitR7UnitBind178
import SplitR7ThirdPhysical178
import SplitR7Frames178

namespace RectangularH3.SmallWide.Split178
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.Packet.Star
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split159.Pilot RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split166
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split169
open RectangularH3.FirstAxes.SixOne
open RectangularH3.SmallWide.Split174 RectangularH3.SmallWide.Split175
noncomputable section

def r7MixedSource (D : R7Frame) (E4 : R7E4) (E5 : R7E5) (x : Params → ℂ) :
    R7Seat → Fin 26 → Coords 66 :=
  Sum.elim (fun i j => midRaw x (r7Block.labels i j))
    (fun i => r7PhysicalMid E4 E5 (r7Frames D) x (r7NestedSlots i))

theorem r7_source_origin (D : R7Frame) (E4 : R7E4) (E5 : R7E5)
    (h0 : R7Free4 E4) (h1 : R7Free5 E5) (x : Params → ℂ) (q : ThirdParams → ℂ)
    (hF : ∀ g, QuotientSplit (labels (midRaw x) (lab roster g)) (Hc (r7Frames D) x g))
    (hP : ∀ i (j : Pick i),
      (((labels (midRaw x) (lab roster i))*Hc (r7Frames D) x (next i)).submatrix j id).det≠0)
    (s : R7Seat) (j : Fin 26) :
    box (axis (7 : Fin 15)) (r7MixedSource D E4 E5 x s j) (commonThirdRaw q (r7JointLabel s j)) ∈
      sameRaw roster next address (midRaw x) (commonThirdRaw q) := by
  rcases s with s|s
  · exact r7_unit_origin_on_full_table (r7Frames D) x (commonThirdRaw q) hF hP s j
  · change box (axis (7 : Fin 15))
      (r7PhysicalMid E4 E5 (r7Frames D) x (r7NestedSlots s) j)
      (commonThirdRaw q (r7Third (r7NestedSlots s) j)) ∈
        sameRaw roster next address (midRaw x) (commonThirdRaw q)
    rw [r7_third_eq_physical]
    exact r7_physical_origin (r7Frames D) x (commonThirdRaw q) hF hP E4 E5 h0 h1 (r7NestedSlots s) j

theorem r7_source_projection (D : R7Frame) (E4 : R7E4) (E5 : R7E5) (x : Params → ℂ)
    (s : R7Seat) (j : Fin 26) :
    vecMul (r7MixedSource D E4 E5 x s j) (Hc (r7Frames D) x 7) =
       ((r7AllMiddle D (r7FixedS D) (r7FixedE E4 E5) s).map (eval x)).col j := by
  rcases s with s|s
  · have he : Hc (r7Frames D) x 7 =
        (polyHead (b:=66) (s:=40) D (markRows own7)).map (eval x) := by
      exact congrArg (fun T : R7Frame =>
        (polyHead (b:=66) (s:=40) T (markRows own7)).map (eval x)) (r7_frames_seven D)
    rw [he]
    exact (unitPoly_col r7Block D s x j).symm
  · rw [common_Hc_eval, r7_frames_seven]
    exact r7_nested_physical_eval D E4 E5 x s j

theorem receiver7_single_guard (D : R7Frame) (T : ThirdFrame 7) :
    ∃ (E4 : R7E4) (E5 : R7E5),
      ReceiverExport 7 T (r7AllMiddle D (r7FixedS D) (r7FixedE E4 E5)) r7JointLabel := by
  obtain ⟨E4,E5,h1,h2⟩ := r7_donor_frames
  obtain ⟨x,q,hxq⟩ := r7_joint_local D (r7FixedS D) (r7FixedE E4 E5) (r7_fixed_disj D) T
  exact ⟨E4,E5,common_receiver_export 7 (r7Frames D) T
    (r7AllMiddle D (r7FixedS D) (r7FixedE E4 E5)) r7JointLabel (r7MixedSource D E4 E5)
    ⟨Sum.elim x q,hxq⟩ (r7_source_origin D E4 E5 h1 h2) (r7_source_projection D E4 E5)⟩

theorem receiver7_full_slice :
    ∃ y : ListOf 593 66, ∃ z : ListOf 593 118, ∀ u : Ambient 15 66 118,
      (∀ t : Fin 15 × Fin 66 × Fin 118,t.1≠7 → u t=0) →
      u ∈ sameRaw roster next address y z := by
  obtain ⟨_,_,h⟩ := receiver7_single_guard finSumFinEquiv finSumFinEquiv
  exact common_slice_of_export h

#print axioms receiver7_full_slice
#print axioms receiver7_single_guard
end
end RectangularH3.SmallWide.Split178
