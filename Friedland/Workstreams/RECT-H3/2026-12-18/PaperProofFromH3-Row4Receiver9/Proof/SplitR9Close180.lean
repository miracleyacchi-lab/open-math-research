import SplitReceiverExport175
import SixOneCommonSurj140
import SplitR9JointRank180
import SplitR9BankPhysical180
import SplitR9DonorFrames180
import SplitR9UnitBind180
import SplitR9ThirdPhysical180
import SplitR9Frames180

namespace RectangularH3.SmallWide.Split180
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.Packet.Star
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split159.Pilot RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split166
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split169
open RectangularH3.FirstAxes.SixOne
open RectangularH3.SmallWide.Split174 RectangularH3.SmallWide.Split175
noncomputable section

def r9MixedSource (D : R9Frame) (E6 : R9E6) (E7 : R9E7) (x : Params → ℂ) :
    R9Seat → Fin 26 → Coords 66 :=
  Sum.elim (fun i j => midRaw x (r9Block.labels i j))
    (fun i => r9PhysicalMid E6 E7 (r9Frames D) x (r9NestedSlots i))

theorem r9_source_origin (D : R9Frame) (E6 : R9E6) (E7 : R9E7)
    (h0 : R9Free6 E6) (h1 : R9Free7 E7) (x : Params → ℂ) (q : ThirdParams → ℂ)
    (hF : ∀ g, QuotientSplit (labels (midRaw x) (lab roster g)) (Hc (r9Frames D) x g))
    (hP : ∀ i (j : Pick i),
      (((labels (midRaw x) (lab roster i))*Hc (r9Frames D) x (next i)).submatrix j id).det≠0)
    (s : R9Seat) (j : Fin 26) :
    box (axis (9 : Fin 15)) (r9MixedSource D E6 E7 x s j) (commonThirdRaw q (r9JointLabel s j)) ∈
      sameRaw roster next address (midRaw x) (commonThirdRaw q) := by
  rcases s with s|s
  · exact r9_unit_origin_on_full_table (r9Frames D) x (commonThirdRaw q) hF hP s j
  · change box (axis (9 : Fin 15))
      (r9PhysicalMid E6 E7 (r9Frames D) x (r9NestedSlots s) j)
      (commonThirdRaw q (r9Third (r9NestedSlots s) j)) ∈
        sameRaw roster next address (midRaw x) (commonThirdRaw q)
    rw [r9_third_eq_physical]
    exact r9_physical_origin (r9Frames D) x (commonThirdRaw q) hF hP E6 E7 h0 h1 (r9NestedSlots s) j

theorem r9_source_projection (D : R9Frame) (E6 : R9E6) (E7 : R9E7) (x : Params → ℂ)
    (s : R9Seat) (j : Fin 26) :
    vecMul (r9MixedSource D E6 E7 x s j) (Hc (r9Frames D) x 9) =
       ((r9AllMiddle D (r9FixedS D) (r9FixedE E6 E7) s).map (eval x)).col j := by
  rcases s with s|s
  · have he : Hc (r9Frames D) x 9 =
        (polyHead (b:=66) (s:=40) D (markRows own9)).map (eval x) := by
      exact congrArg (fun T : R9Frame =>
        (polyHead (b:=66) (s:=40) T (markRows own9)).map (eval x)) (r9_frames_nine D)
    rw [he]
    exact (unitPoly_col r9Block D s x j).symm
  · rw [common_Hc_eval, r9_frames_nine]
    exact r9_nested_physical_eval D E6 E7 x s j

theorem receiver9_single_guard (D : R9Frame) (T : ThirdFrame 9) :
    ∃ (E6 : R9E6) (E7 : R9E7),
      ReceiverExport 9 T (r9AllMiddle D (r9FixedS D) (r9FixedE E6 E7)) r9JointLabel := by
  obtain ⟨E6,E7,h1,h2⟩ := r9_donor_frames
  obtain ⟨x,q,hxq⟩ := r9_joint_local D (r9FixedS D) (r9FixedE E6 E7) (r9_fixed_disj D) T
  exact ⟨E6,E7,common_receiver_export 9 (r9Frames D) T
    (r9AllMiddle D (r9FixedS D) (r9FixedE E6 E7)) r9JointLabel (r9MixedSource D E6 E7)
    ⟨Sum.elim x q,hxq⟩ (r9_source_origin D E6 E7 h1 h2) (r9_source_projection D E6 E7)⟩

theorem receiver9_full_slice :
    ∃ y : ListOf 593 66, ∃ z : ListOf 593 118, ∀ u : Ambient 15 66 118,
      (∀ t : Fin 15 × Fin 66 × Fin 118,t.1≠9 → u t=0) →
      u ∈ sameRaw roster next address y z := by
  obtain ⟨_,_,h⟩ := receiver9_single_guard finSumFinEquiv finSumFinEquiv
  exact common_slice_of_export h

#print axioms receiver9_full_slice
#print axioms receiver9_single_guard
end
end RectangularH3.SmallWide.Split180
