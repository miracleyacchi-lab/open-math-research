import SplitOwner13AllRows164
import SplitPilotDonor12Origin164
import SplitPilotSuccessorOrigin164
import SplitNestedReadback164
import SplitReceiver39_164

namespace RectangularH3.SmallWide.Split165
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.Packet.Star
open RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split153 RectangularH3.SmallWide.Split154
open RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split158.Pilot
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split163
open RectangularH3.SmallWide.Split164 RectangularH3.SmallWide.Split161
noncomputable section

abbrev P := MvPolynomial (RawVar 593 66) ℂ
abbrev RecFrame := Pilot2527.RecFrame
abbrev DonorFrame := Pilot2527.DonorFrame

def nestedSeat39 : NestedSeat → Seat39
  | .inl h => .inl h
  | .inr t => .inr (.inl t)

def nestedMiddle
    (E₁ : Fin 40 ⊕ Fin 26 ≃ Fin 66) (E₂ : RecFrame)
    (E : Fin 26 ⊕ Fin 14 ≃ Fin 40) (D : DonorFrame)
    (y : ListOf 593 66) : NestedSeat → Fin 27 → Fin 66 → ℂ
  | .inl h,j => fun i => eval (fun x => y x.1 x.2)
      (polyMiddle13 h E₁ E ((axes13 h).symm j) i)
  | .inr t,j => fun i => eval (fun x => y x.1 x.2)
      (Pilot2527.polyMiddle t E₂ D ((Pilot2527.seats t).symm j) i)

def nestedIndex : (s : NestedSeat) → Fin 27 → Ticket s
  | .inl h,j => owner13Ticket h ((axes13 h).symm j)
  | .inr t,j => owner12Ticket t ((Pilot2527.seats t).symm j)

/-- Exact third source, in the actual middle-matrix column order.
Earlier-tail and successor-plain rows use the evaluation, not their
middle-factor mark. -/
def nestedPhys (s : NestedSeat) (j : Fin 27) : Fin 593 :=
  ticketThird s (nestedIndex s j)

theorem nestedPhys_third (z : ListOf 593 118) (G : Matrix (Fin 118) (Fin 39) ℂ)
    (hfull : ∀ t : Exterior roster next 0,
      vecMul (z t.val) G=axis (thirdAssigned 0 t.val))
    (s : NestedSeat) (j : Fin 27) :
    vecMul (z (nestedPhys s j)) G=axis (nestedSlot s) :=
  nested_ticket_third_source z G hfull s (nestedIndex s j)

theorem owner13_third_eq (h : Fin 6) (j : Rows13 h) :
    ticketThird (.inl h) (owner13Ticket h j)=thirdEval13 h j := by
  rw [owner13_third_readback]
  rcases j with j|j
  · change combEval (.inl h)=lab roster Split160.Pilot09.donor (tag13 h)
    exact (Fin.ext (label13 h)).symm
  · rfl

private theorem eval12_third_eq (t : Fin 3) :
    combEval (.inr t)=lab roster 12 (Pilot2527.eval12 t) :=
  (Fin.ext (Pilot2527.eval12_raw t)).symm

private theorem successor_third_eq (t : Fin 3) (j : Fin 15) :
    successorEval (.inr t) j=lab roster 13 (Pilot2527.eval13 t) :=
  (Fin.ext (Pilot2527.eval13_raw t)).symm

/-- All nine nested physical rows families on arbitrary common raw
marks, with one owner-13 head quotient and one owner-14 head quotient.
No local witness is substituted for the evaluated polynomial middle. -/
theorem nested_row_origin
    (E₁ : Fin 40 ⊕ Fin 26 ≃ Fin 66) (E₂ : RecFrame)
    (E : Fin 26 ⊕ Fin 14 ≃ Fin 40) (D : DonorFrame)
    (hE : ∀ j,outPart E j=Split160.Pilot09.fixed j)
    (hD : ∀ j,outPart D j=Pilot2527.fixed j)
    (y : ListOf 593 66) (z : ListOf 593 118)
    (h13 : QuotientSplit (labels y (lab roster 13))
      (literalHeadQuotient (Pilot2527.succFrame E₂) (labels y (lab roster 13))))
    (h14 : QuotientSplit (labels y (lab roster 14))
      (literalHeadQuotient E₁ (labels y (lab roster 14))))
    (hg12 : ∀ k : Fin 26 ↪ Fin 39,
      ((labels y (lab roster 12)*literalHeadQuotient (Pilot2527.succFrame E₂)
        (labels y (lab roster 13))).submatrix k id).det≠0)
    (hg13 : ∀ k : Fin 26 ↪ Fin 40,
      ((labels y (lab roster 13)*literalHeadQuotient E₁
        (labels y (lab roster 14))).submatrix k id).det≠0)
    (s : NestedSeat) (j : Fin 27) :
    box (axis 0) (nestedMiddle E₁ E₂ E D y s j) (z (nestedPhys s j)) ∈
      sameRaw roster next address y z := by
  rcases s with h|t
  · change box (axis 0) (fun i => eval (fun x => y x.1 x.2)
        (polyMiddle13 h E₁ E ((axes13 h).symm j) i))
      (z (ticketThird (.inl h) (owner13Ticket h ((axes13 h).symm j)))) ∈ _
    rw [owner13_third_eq]
    exact all_physical_rows13 h y z E₁ E hE h14 (hg13 (inPart E)) ((axes13 h).symm j)
  · let l : Pilot2527.Rows t ⊕ Pilot2527.Plain := (Pilot2527.seats t).symm j
    change box (axis 0)
      (fun i => eval (fun x => y x.1 x.2) (Pilot2527.polyMiddle t E₂ D l i))
      (z (ticketThird (.inr t) (owner12Ticket t l))) ∈ _
    rw [Pilot2527.eval_polyMiddle,owner12_third_readback]
    let H := literalHeadQuotient (Pilot2527.succFrame E₂) (Pilot2527.owner13 y)
    let H' := literalHeadQuotient E₁ (labels y (lab roster 14))
    rcases l with (a|a)|(a|a)
    · change box (axis 0)
        (vecMul (Pilot2527.coeff t D (Pilot2527.owner12 y*H) (.inl a)) (Pilot2527.owner12 y))
        (z (combEval (.inr t))) ∈ _
      rw [eval12_third_eq]
      by_cases ha : 0<a.val
      · exact Pilot2527.donor12_actual_earlier t y z H h13 D hD (hg12 (inPart D)) a ha
      · have he : Pilot2527.units t a=Pilot2527.eval12 t := by
          apply Fin.ext
          rw [Pilot2527.eval12_val]
          change 21+t.val-a.val=21+t.val
          omega
        change box (axis 0) (vecMul (Pi.single (Pilot2527.units t a) 1) (Pilot2527.owner12 y))
          (z (lab roster 12 (Pilot2527.eval12 t))) ∈ _
        rw [Matrix.single_one_vecMul,he]
        exact ordinary_split_row _ _ _ _ _ _ _ _ _
    · change box (axis 0)
        (vecMul (Pilot2527.coeff t D (Pilot2527.owner12 y*H) (.inr a)) (Pilot2527.owner12 y))
        (z (combEval (.inr t))) ∈ _
      rw [eval12_third_eq]
      exact Pilot2527.donor12_actual_core t y z H h13 D hD a
    · change box (axis 0) (y (Pilot2527.completion t a))
        (z (completionMark (.inr t) a)) ∈ _
      exact ordinary_split_row _ _ _ _ _ _ _ _ _
    · change box (axis 0) (Pilot2527.owner13 y (Pilot2527.succRow a))
        (z (successorEval (.inr t) a)) ∈ _
      rw [successor_third_eq]
      obtain ⟨Q,_,hQ⟩ := Pilot2527.successor13_ticket_origin t y z H' h14
      exact hQ (hg13 (inPart Q)) a


#print axioms nestedPhys_third
#print axioms nested_row_origin
end
end RectangularH3.SmallWide.Split165
