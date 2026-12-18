import SplitReceiverExport175
import SixOneCommonSurj140
import SplitR6JointRank177
import SplitR6BankPhysical177
import SplitR6DonorFrames177
import SplitR6UnitBind177
import SplitR6ThirdPhysical177
import SplitR6Frames177

namespace RectangularH3.SmallWide.Split177
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.Packet.Star
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split159.Pilot RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split166
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split169
open RectangularH3.FirstAxes.SixOne
open RectangularH3.SmallWide.Split174 RectangularH3.SmallWide.Split175
noncomputable section

def r6MixedSource (D : R6Frame) (E3 : R6E3) (E4 : R6E4) (x : Params → ℂ) :
    R6Seat → Fin 27 → Coords 66 :=
  Sum.elim (fun i j => midRaw x (r6Block.labels i j))
    (fun i => r6PhysicalMid E3 E4 (r6Frames D) x (r6NestedSlots i))

theorem r6_source_origin (D : R6Frame) (E3 : R6E3) (E4 : R6E4)
    (h0 : R6Free3 E3) (h1 : R6Free4 E4) (x : Params → ℂ) (q : ThirdParams → ℂ)
    (hF : ∀ g, QuotientSplit (labels (midRaw x) (lab roster g)) (Hc (r6Frames D) x g))
    (hP : ∀ i (j : Pick i),
      (((labels (midRaw x) (lab roster i))*Hc (r6Frames D) x (next i)).submatrix j id).det≠0)
    (s : R6Seat) (j : Fin 27) :
    box (axis (6 : Fin 15)) (r6MixedSource D E3 E4 x s j) (commonThirdRaw q (r6JointLabel s j)) ∈
      sameRaw roster next address (midRaw x) (commonThirdRaw q) := by
  rcases s with s|s
  · exact r6_unit_origin_on_full_table (r6Frames D) x (commonThirdRaw q) hF hP s j
  · change box (axis (6 : Fin 15))
      (r6PhysicalMid E3 E4 (r6Frames D) x (r6NestedSlots s) j)
      (commonThirdRaw q (r6Third (r6NestedSlots s) j)) ∈
        sameRaw roster next address (midRaw x) (commonThirdRaw q)
    rw [r6_third_eq_physical]
    exact r6_physical_origin (r6Frames D) x (commonThirdRaw q) hF hP E3 E4 h0 h1 (r6NestedSlots s) j

theorem r6_source_projection (D : R6Frame) (E3 : R6E3) (E4 : R6E4) (x : Params → ℂ)
    (s : R6Seat) (j : Fin 27) :
    vecMul (r6MixedSource D E3 E4 x s j) (Hc (r6Frames D) x 6) =
       ((r6AllMiddle D (r6FixedS D) (r6FixedE E3 E4) s).map (eval x)).col j := by
  rcases s with s|s
  · have he : Hc (r6Frames D) x 6 =
        (polyHead (b:=66) (s:=39) D (markRows own6)).map (eval x) := by
      exact congrArg (fun T : R6Frame =>
        (polyHead (b:=66) (s:=39) T (markRows own6)).map (eval x)) (r6_frames_six D)
    rw [he]
    exact (unitPoly_col r6Block D s x j).symm
  · rw [common_Hc_eval, r6_frames_six]
    exact r6_nested_physical_eval D E3 E4 x s j

theorem receiver6_single_guard (D : R6Frame) (T : ThirdFrame 6) :
    ∃ (E3 : R6E3) (E4 : R6E4),
      ReceiverExport 6 T (r6AllMiddle D (r6FixedS D) (r6FixedE E3 E4)) r6JointLabel := by
  obtain ⟨E3,E4,h1,h2⟩ := r6_donor_frames
  obtain ⟨x,q,hxq⟩ := r6_joint_local D (r6FixedS D) (r6FixedE E3 E4) (r6_fixed_disj D) T
  exact ⟨E3,E4,common_receiver_export 6 (r6Frames D) T
    (r6AllMiddle D (r6FixedS D) (r6FixedE E3 E4)) r6JointLabel (r6MixedSource D E3 E4)
    ⟨Sum.elim x q,hxq⟩ (r6_source_origin D E3 E4 h1 h2) (r6_source_projection D E3 E4)⟩

theorem receiver6_full_slice :
    ∃ y : ListOf 593 66, ∃ z : ListOf 593 118, ∀ u : Ambient 15 66 118,
      (∀ t : Fin 15 × Fin 66 × Fin 118,t.1≠6 → u t=0) →
      u ∈ sameRaw roster next address y z := by
  obtain ⟨_,_,h⟩ := receiver6_single_guard finSumFinEquiv finSumFinEquiv
  exact common_slice_of_export h

#print axioms receiver6_full_slice
#print axioms receiver6_single_guard
end
end RectangularH3.SmallWide.Split177
