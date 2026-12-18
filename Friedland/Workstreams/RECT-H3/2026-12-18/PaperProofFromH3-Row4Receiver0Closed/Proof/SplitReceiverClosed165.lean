import SplitReceiverAssemble165
import SplitNestedOrigins165

namespace RectangularH3.SmallWide.Split165
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.Packet.Star
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split158.Pilot
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split159.Pilot RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split164 RectangularH3.SmallWide.Split164.Pilot2527
noncomputable section

theorem Hc_read (F : Frames) (p : Params → ℂ) (g : Fin 15) :
    Hc F p g=literalHeadQuotient (F g) (labels (midRaw p) (lab roster g)) := by
  unfold Hc Hp
  rw [eval_polyHead]
  congr 1
  ext i j
  change eval p (rawPoly (lab roster g i) j)=p (lab roster g i,j)
  simp only [rawPoly,eval_X]

def fillNested (W : Receiver0Data) (s : NestedSeat) : SeatCertificate W (nestedSeat39 s) := by
  let F := frames W.A W.B
  let y := midRaw W.p
  have L13 : Hc F W.p 13 = literalHeadQuotient (s:=40) (b:=66) (succFrame W.B) (labels y (lab roster 13)) :=
    (Hc_read F W.p 13).trans (congrArg (fun E : Fin 40 ⊕ Fin 26 ≃ Fin 66 =>
      literalHeadQuotient (s:=40) (b:=66) E (labels y (lab roster 13))) (frames13 W.A W.B))
  have L14 : Hc F W.p 14 = literalHeadQuotient (s:=40) (b:=66) W.A (labels y (lab roster 14)) :=
    (Hc_read F W.p 14).trans (congrArg (fun E : Fin 40 ⊕ Fin 26 ≃ Fin 66 =>
      literalHeadQuotient (s:=40) (b:=66) E (labels y (lab roster 14))) (frames14 W.A W.B))
  have L0 : recvF W = literalHeadQuotient (s:=39) (b:=66) W.B (labels y (lab roster 0)) :=
    (recvF_exact W).trans ((Hc_read F W.p 0).trans (congrArg (fun E : Fin 39 ⊕ Fin 27 ≃ Fin 66 =>
      literalHeadQuotient (s:=39) (b:=66) E (labels y (lab roster 0))) (frames0 W.A W.B)))
  have h13 := (congrArg (fun A : Matrix (Fin 66) (Fin 26) ℂ =>
    QuotientSplit (labels y (lab roster 13)) A) L13).mp (W.heads 13)
  have h14 := (congrArg (fun A : Matrix (Fin 66) (Fin 26) ℂ =>
    QuotientSplit (labels y (lab roster 14)) A) L14).mp (W.heads 14)
  have hg12 (k : Fin 26 ↪ Fin 39) :
      ((labels y (lab roster 12)*literalHeadQuotient (s:=40) (b:=66) (succFrame W.B)
        (labels y (lab roster 13))).submatrix k id).det≠0 :=
    (congrArg (fun A : Matrix (Fin 66) (Fin 26) ℂ =>
       ((labels y (lab roster 12)*A).submatrix k id).det≠0) L13).mp (W.pivots 12 k)
  have hg13 (k : Fin 26 ↪ Fin 40) :
      ((labels y (lab roster 13)*literalHeadQuotient (s:=40) (b:=66) W.A
        (labels y (lab roster 14))).submatrix k id).det≠0 :=
    (congrArg (fun A : Matrix (Fin 66) (Fin 26) ℂ =>
       ((labels y (lab roster 13)*A).submatrix k id).det≠0) L14).mp (W.pivots 13 k)
  refine ⟨nestedMiddle W.A W.B W.E W.D y s,fun j => W.z (nestedPhys s j),?_,?_⟩
  · intro j
    exact nested_row_origin W.A W.B W.E W.D W.alignE W.alignD y W.z h13 h14 hg12 hg13 s j
  · intro j
    have h := nested_pair_source W.A W.B W.E W.D W.p W.z W.G W.thirdAt s j
    have he := congrArg (fun A : Matrix (Fin 66) (Fin 27) ℂ =>
      pair (vecMul (nestedMiddle W.A W.B W.E W.D y s j) A) (vecMul (W.z (nestedPhys s j)) W.G)) L0
    exact he.trans h

/-- Receiver 0 is ready in the actual common split family, with the
heads and all 1053 genuine rows included. Other receivers are not claimed. -/
theorem receiver0_ready :
    ∃ y : ListOf 593 66, ∃ z : ListOf 593 118,
      Nonempty (ReceiverReady roster next address y z 0) := by
  obtain ⟨W⟩ := receiver0Data_exists
  exact ⟨midRaw W.p,W.z,assemble_receiver0 W
    (fun h => fillNested W (.inl h)) (fun t => fillNested W (.inr t))⟩

#print axioms receiver0_ready
end
end RectangularH3.SmallWide.Split165
