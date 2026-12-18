import SplitReceiverOpen176
import SplitReceiver1Closed169

namespace RectangularH3.SmallWide.Split177
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.Packet.Star
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split159.Pilot RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split163 RectangularH3.SmallWide.Split165
open RectangularH3.SmallWide.Split167 RectangularH3.SmallWide.Split168
open RectangularH3.SmallWide.Split169 RectangularH3.SmallWide.Split174
open RectangularH3.SmallWide.Split175 RectangularH3.SmallWide.Split176
noncomputable section

def r1OpenThird : R1Seat → Fin 26 → Fin 593 :=
  Sum.elim r1NestedThird unit1Third

def r1OpenMid (W : R1Data) (x : Params → ℂ) : R1Seat → Fin 26 → Coords 66 :=
  Sum.elim (r1NestedMiddle W.S W.S' W.E W.E' (midRaw x))
    (fun s j => midRaw x (label1 s j))

def r1OpenFrames (W : R1Data) : Frames := frames1 W.R W.S W.S'

private theorem r1_open_head0 (W : R1Data) (x : Params → ℂ) :
    Hc (r1OpenFrames W) x 0 =
      literalHeadQuotient (s:=39) (b:=66) W.S (labels (midRaw x) (lab roster 0)) :=
  (common_Hc_eval (r1OpenFrames W) x 0).trans
    (congrArg (fun E : S0 => literalHeadQuotient (s:=39) (b:=66) E
      (labels (midRaw x) (lab roster 0))) (frames1_zero W.R W.S W.S'))

private theorem r1_open_head14 (W : R1Data) (x : Params → ℂ) :
    Hc (r1OpenFrames W) x 14 =
      literalHeadQuotient (s:=40) (b:=66) W.S' (labels (midRaw x) (lab roster 14)) :=
  (common_Hc_eval (r1OpenFrames W) x 14).trans
    (congrArg (fun E : S14 => literalHeadQuotient (s:=40) (b:=66) E
      (labels (midRaw x) (lab roster 14))) (frames1_fourteen W.R W.S W.S'))

private theorem r1_open_head1 (W : R1Data) (x : Params → ℂ) :
    Hc (r1OpenFrames W) x 1 =
      literalHeadQuotient (s:=40) (b:=66) W.R (labels (midRaw x) (lab roster 1)) :=
  (common_Hc_eval (r1OpenFrames W) x 1).trans
    (congrArg (fun E : Rec => literalHeadQuotient (s:=40) (b:=66) E
      (labels (midRaw x) (lab roster 1))) (frames1_one W.R W.S W.S'))

theorem r1_open_actual (W : R1Data) (x : Params → ℂ) (q : ThirdParams → ℂ)
    (hF : ∀ i, QuotientSplit (labels (midRaw x) (lab roster i)) (Hc (r1OpenFrames W) x i))
    (hP : ∀ i (j : Pick i),
      (((labels (midRaw x) (lab roster i))*Hc (r1OpenFrames W) x (next i)).submatrix j id).det≠0)
    (s : R1Seat) (j : Fin 26) :
    box (axis (1 : Fin 15)) (r1OpenMid W x s j) (commonThirdRaw q (r1OpenThird s j)) ∈
      sameRaw roster next address (midRaw x) (commonThirdRaw q) := by
  rcases s with t|s
  · exact r1_nested_origin W.S W.S' W.E W.E' W.alignE W.alignE'
      (midRaw x) (commonThirdRaw q)
      ((congrArg (fun A : Matrix (Fin 66) (Fin 27) ℂ =>
        QuotientSplit (labels (midRaw x) (lab roster 0)) A) (r1_open_head0 W x)).mp (hF 0))
      ((congrArg (fun A : Matrix (Fin 66) (Fin 26) ℂ =>
        QuotientSplit (labels (midRaw x) (lab roster 14)) A) (r1_open_head14 W x)).mp (hF 14))
      ((congrArg (fun A : Matrix (Fin 66) (Fin 27) ℂ =>
        ((labels (midRaw x) (lab roster 14)*A).submatrix (inPart W.E) id).det≠0)
        (r1_open_head0 W x)).mp (hP 14 (inPart W.E)))
      ((congrArg (fun A : Matrix (Fin 66) (Fin 26) ℂ =>
        ((labels (midRaw x) (lab roster 13)*A).submatrix (inPart W.E') id).det≠0)
        (r1_open_head14 W x)).mp (hP 13 (inPart W.E'))) t j
  · exact receiver1_unit_origin (r1OpenFrames W) x (commonThirdRaw q) hF hP s j

theorem r1_open_mid_projection (W : R1Data) (x : Params → ℂ) (s : R1Seat) (j : Fin 26) :
    vecMul (r1OpenMid W x s j) (Hc (r1OpenFrames W) x 1) =
      ((receiver1Middle W.R W.S W.S' W.E W.E' s).map (eval x)).col j := by
  rcases s with t|s
  · have he := congrArg (fun F : Matrix (Fin 66) (Fin 26) ℂ =>
        vecMul (r1OpenMid W x (.inl t) j) F) (r1_open_head1 W x)
    exact he.trans (r1_nested_middle_projected W.R W.S W.S' W.E W.E' x t j)
  · have h : Hc (r1OpenFrames W) x 1 =
          (polyHead (b:=66) (s:=40) W.R (markRows own1)).map (eval x) :=
      congrArg (fun E : Rec =>
        (polyHead (b:=66) (s:=40) E (markRows own1)).map (eval x))
        (frames1_one W.R W.S W.S')
    exact (congrArg (fun F : Matrix (Fin 66) (Fin 26) ℂ =>
      vecMul (r1OpenMid W x (.inr s) j) F) h).trans (unitPoly_col r1block W.R s x j).symm

theorem open_receiver1 : ReceiverOpen 1 := by
  obtain ⟨W⟩ := r1Data_exists (finSumFinEquiv : Rec)
  let T : ThirdFrame 1 := finSumFinEquiv
  let M := receiver1Middle W.R W.S W.S' W.E W.E'
  obtain ⟨q,_,hz⟩ := full_segmented_third 1 T
  have hl : Function.Surjective (((commonJointMatrix 1 T M r1OpenThird).map
          (eval (Sum.elim W.x q))).mulVec) := by
    apply common_joint_surj 1 T M r1OpenThird r1SeatEquiv W.x q W.rank
    intro s j
    rcases s with t|s
    · exact r1_nested_third_of_full (commonThirdRaw q)
        ((commonThirdPoly 1 T).map (eval q)) hz t j
    · exact r1_unit_third_factor_of_full (commonThirdRaw q)
        ((commonThirdPoly 1 T).map (eval q)) hz s j
  exact receiver_open_of_export (common_receiver_export 1 (r1OpenFrames W) T M r1OpenThird
    (r1OpenMid W) ⟨_,hl⟩ (r1_open_actual W) (r1_open_mid_projection W))

#print axioms open_receiver1
end
end RectangularH3.SmallWide.Split177
