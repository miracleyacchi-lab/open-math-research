import SplitReceiverExport175
import SixOneCommonSurj140
import SplitR11JointRank182
import SplitR11BankPhysical182
import SplitR11DonorFrames182
import SplitR11UnitBind182
import SplitR11ThirdPhysical182
import SplitR11Frames182

namespace RectangularH3.SmallWide.Split182
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.Packet.Star
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split159.Pilot RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split166
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split169
open RectangularH3.FirstAxes.SixOne
open RectangularH3.SmallWide.Split174 RectangularH3.SmallWide.Split175
noncomputable section

def r11MixedSource (D : R11Frame) (E8 : R11E8) (E9 : R11E9) (x : Params → ℂ) :
    R11Seat → Fin 26 → Coords 66 :=
  Sum.elim (fun i j => midRaw x (r11Block.labels i j))
    (fun i => r11PhysicalMid E8 E9 (r11Frames D) x (r11NestedSlots i))

theorem r11_source_origin (D : R11Frame) (E8 : R11E8) (E9 : R11E9)
    (h0 : R11Free8 E8) (h1 : R11Free9 E9) (x : Params → ℂ) (q : ThirdParams → ℂ)
    (hF : ∀ g, QuotientSplit (labels (midRaw x) (lab roster g)) (Hc (r11Frames D) x g))
    (hP : ∀ i (j : Pick i),
      (((labels (midRaw x) (lab roster i))*Hc (r11Frames D) x (next i)).submatrix j id).det≠0)
    (s : R11Seat) (j : Fin 26) :
    box (axis (11 : Fin 15)) (r11MixedSource D E8 E9 x s j) (commonThirdRaw q (r11JointLabel s j)) ∈
      sameRaw roster next address (midRaw x) (commonThirdRaw q) := by
  rcases s with s|s
  · exact r11_unit_origin_on_full_table (r11Frames D) x (commonThirdRaw q) hF hP s j
  · change box (axis (11 : Fin 15))
      (r11PhysicalMid E8 E9 (r11Frames D) x (r11NestedSlots s) j)
      (commonThirdRaw q (r11Third (r11NestedSlots s) j)) ∈
        sameRaw roster next address (midRaw x) (commonThirdRaw q)
    rw [r11_third_eq_physical]
    exact r11_physical_origin (r11Frames D) x (commonThirdRaw q) hF hP E8 E9 h0 h1 (r11NestedSlots s) j

theorem r11_source_projection (D : R11Frame) (E8 : R11E8) (E9 : R11E9) (x : Params → ℂ)
    (s : R11Seat) (j : Fin 26) :
    vecMul (r11MixedSource D E8 E9 x s j) (Hc (r11Frames D) x 11) =
       ((r11AllMiddle D (r11FixedS D) (r11FixedE E8 E9) s).map (eval x)).col j := by
  rcases s with s|s
  · have he : Hc (r11Frames D) x 11 =
        (polyHead (b:=66) (s:=40) D (markRows own11)).map (eval x) := by
      exact congrArg (fun T : R11Frame =>
        (polyHead (b:=66) (s:=40) T (markRows own11)).map (eval x)) (r11_frames_eleven D)
    rw [he]
    exact (unitPoly_col r11Block D s x j).symm
  · rw [common_Hc_eval, r11_frames_eleven]
    exact r11_nested_physical_eval D E8 E9 x s j

theorem receiver11_single_guard (D : R11Frame) (T : ThirdFrame 11) :
    ∃ (E8 : R11E8) (E9 : R11E9),
      ReceiverExport 11 T (r11AllMiddle D (r11FixedS D) (r11FixedE E8 E9)) r11JointLabel := by
  obtain ⟨E8,E9,h1,h2⟩ := r11_donor_frames
  obtain ⟨x,q,hxq⟩ := r11_joint_local D (r11FixedS D) (r11FixedE E8 E9) (r11_fixed_disj D) T
  exact ⟨E8,E9,common_receiver_export 11 (r11Frames D) T
    (r11AllMiddle D (r11FixedS D) (r11FixedE E8 E9)) r11JointLabel (r11MixedSource D E8 E9)
    ⟨Sum.elim x q,hxq⟩ (r11_source_origin D E8 E9 h1 h2) (r11_source_projection D E8 E9)⟩

#print axioms receiver11_single_guard
end
end RectangularH3.SmallWide.Split182
