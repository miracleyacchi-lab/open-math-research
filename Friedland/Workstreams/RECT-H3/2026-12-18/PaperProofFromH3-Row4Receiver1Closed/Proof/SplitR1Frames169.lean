import SplitR1Assemble168
import SplitReceiverClosed165
import SplitR1NestedReadback168
import SplitReceiver1NestedThird168

namespace RectangularH3.SmallWide.Split168
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split158.Pilot
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split159.Pilot RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split167
noncomputable section

theorem frames1_zero (R : Rec) (S : S0) (S' : S14) : frames1 R S S' 0=S := by
  rw [frames1,dif_neg (by decide : (0 : Fin 15) ≠ 1),dif_pos rfl]

theorem frames1_fourteen (R : Rec) (S : S0) (S' : S14) : frames1 R S S' 14=S' := by
  rw [frames1,dif_neg (by decide : (14 : Fin 15) ≠ 1),dif_neg (by decide : (14 : Fin 15) ≠ 0),dif_pos rfl]

def r1H0 (W : R1Data) : Matrix (Fin 66) (Fin 27) ℂ :=
  literalHeadQuotient (s:=39) (b:=66) W.S (labels (midRaw W.x) (lab roster 0))

def r1H14 (W : R1Data) : Matrix (Fin 66) (Fin 26) ℂ :=
  literalHeadQuotient (s:=40) (b:=66) W.S' (labels (midRaw W.x) (lab roster 14))

theorem r1H0_exact (W : R1Data) : Hc (frames1 W.R W.S W.S') W.x 0 = r1H0 W :=
  (Hc_read _ W.x 0).trans (congrArg (fun E : S0 =>
    literalHeadQuotient (s:=39) (b:=66) E (labels (midRaw W.x) (lab roster 0)))
    (frames1_zero W.R W.S W.S'))

theorem r1H14_exact (W : R1Data) : Hc (frames1 W.R W.S W.S') W.x 14 = r1H14 W :=
  (Hc_read _ W.x 14).trans (congrArg (fun E : S14 =>
    literalHeadQuotient (s:=40) (b:=66) E (labels (midRaw W.x) (lab roster 14)))
    (frames1_fourteen W.R W.S W.S'))

theorem r1H0_split (W : R1Data) :
    QuotientSplit (labels (midRaw W.x) (lab roster 0)) (r1H0 W) :=
  (congrArg (fun A : Matrix (Fin 66) (Fin 27) ℂ =>
     QuotientSplit (labels (midRaw W.x) (lab roster 0)) A) (r1H0_exact W)).mp (W.heads 0)

theorem r1H14_split (W : R1Data) :
    QuotientSplit (labels (midRaw W.x) (lab roster 14)) (r1H14 W) :=
  (congrArg (fun A : Matrix (Fin 66) (Fin 26) ℂ =>
     QuotientSplit (labels (midRaw W.x) (lab roster 14)) A) (r1H14_exact W)).mp (W.heads 14)

theorem r1Pivot14 (W : R1Data) (k : Fin 27 ↪ Fin 40) :
    ((labels (midRaw W.x) (lab roster 14)*r1H0 W).submatrix k id).det≠0 :=
  (congrArg (fun A : Matrix (Fin 66) (Fin 27) ℂ =>
     ((labels (midRaw W.x) (lab roster 14)*A).submatrix k id).det≠0) (r1H0_exact W)).mp (W.pivots 14 k)

theorem r1Pivot13 (W : R1Data) (k : Fin 26 ↪ Fin 40) :
    ((labels (midRaw W.x) (lab roster 13)*r1H14 W).submatrix k id).det≠0 :=
  (congrArg (fun A : Matrix (Fin 66) (Fin 26) ℂ =>
     ((labels (midRaw W.x) (lab roster 13)*A).submatrix k id).det≠0) (r1H14_exact W)).mp (W.pivots 13 k)

theorem r1F_lit (W : R1Data) :
    recvF1 W = literalHeadQuotient (s:=40) (b:=66) W.R
      (labels (midRaw W.x) (lab roster 1)) :=
  (recvF1_exact W).trans ((Hc_read _ W.x 1).trans (congrArg (fun E : Rec =>
    literalHeadQuotient (s:=40) (b:=66) E (labels (midRaw W.x) (lab roster 1)))
    (frames1_one W.R W.S W.S')))

#print axioms r1Pivot14
#print axioms r1Pivot13
#print axioms r1F_lit
end
end RectangularH3.SmallWide.Split168
