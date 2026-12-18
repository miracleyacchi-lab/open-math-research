import SplitR2Joint173
import SplitR2CanonicalBridge173

namespace RectangularH3.SmallWide.Split171
open Matrix MvPolynomial Submodule RectangularH3.Packet RectangularH3.Packet.Star
open RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split159.Pilot RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split163 RectangularH3.SmallWide.Split165
open RectangularH3.SmallWide.Split166 RectangularH3.SmallWide.Split167
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split169
open RectangularH3.SmallWide.Split173
noncomputable section

theorem r2RecvF_lit (D : R2FrozenReceiverFrame) (x : Params → ℂ) :
    r2RecvF D x = literalHeadQuotient (s:=39) (b:=66) D
      (labels (midRaw x) (lab roster 2)) :=
  (r2RecvF_exact (r2Frames D) D (r2_frames_two D) x).symm.trans
    ((Hc_read (r2Frames D) x 2).trans (congrArg (fun T : R2FrozenReceiverFrame =>
       literalHeadQuotient (s:=39) (b:=66) T (labels (midRaw x) (lab roster 2)))
       (r2_frames_two D)))

theorem r2_nested_fixed_projection (D : R2FrozenReceiverFrame) (E0 : D0) (E14 : D14)
    (x : Params → ℂ) (s : Fin 12) (j : Fin 27) :
    vecMul (r2NestedLiteralMid E0 E14 (r2Frames D) x s j) (r2RecvF D x) =
      ((r2NestedLiteral s (r2FixedS D s) D (r2FixedE E0 E14 s)).map (eval x)).col j := by
  rw [r2RecvF_lit]
  have h := r2_nested_middle_projected E0 E14 (r2Frames D) x D s j
  rw [r2CanonicalS_fixed D s,r2CanonicalE_fixed E0 E14 s] at h
  exact h

def r2Ready (W : R2Data) :
    @ReceiverReady 15 66 118 593 m roster next address (midRaw W.x) W.z 2 :=
  r2_ready_of_literal (r2Frames W.D) W.D W.x (r2_frames_two W.D)
    W.z W.G W.heads W.pivots W.third W.thirdAt
    W.E0 W.E14 W.alignE0 W.alignE14 (r2FixedS W.D) (r2FixedE W.E0 W.E14) W.rank
    (r2_nested_fixed_projection W.D W.E0 W.E14 W.x)

theorem receiver2_ready :
    ∃ y : ListOf 593 66, ∃ z : ListOf 593 118,
      Nonempty (ReceiverReady roster next address y z 2) := by
  obtain ⟨W⟩ := r2Data_exists finSumFinEquiv
  exact ⟨midRaw W.x,W.z,⟨r2Ready W⟩⟩

/-- One actual configuration covers every ambient tensor supported
on receiver 2. No claim about receivers at the same raw point. -/
theorem receiver2_full_slice :
    ∃ y : ListOf 593 66, ∃ z : ListOf 593 118, ∀ u : Ambient 15 66 118,
      (∀ t : Fin 15 × Fin 66 × Fin 118,t.1≠2 → u t=0) →
      u ∈ sameRaw roster next address y z := by
  obtain ⟨y,z,⟨W⟩⟩ := receiver2_ready
  exact ⟨y,z,fun u hu => receiver_ready_supported_tensor roster next address y z 2 W u hu⟩

#print axioms receiver2_ready
#print axioms receiver2_full_slice
end
end RectangularH3.SmallWide.Split171
