import SplitPilotActualSeat161
import SplitPilotSlot09Bind161
import SplitFixedSeats160

namespace RectangularH3.SmallWide.Split161.Pilot09
open RectangularH3.Packet RectangularH3.Packet.Star
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split160.Pilot09
open Matrix MvPolynomial
noncomputable section

/-- This one seat has an unconditional 27-row witness in the projected
genuine limit space. The witnesses for different receiver seats have
not been asserted to use this same raw tuple. -/
theorem actual_pilot_nested_seat09 :
    ∃ (y : ListOf 593 66) (z : ListOf 593 118)
      (F : Matrix (Fin 66) (Fin 27) ℂ) (G : Matrix (Fin 118) (Fin 39) ℂ)
      (Y : (Repair ⊕ Fin 12) → Coords 66),
      QuotientSplit (head0 y) F ∧
      QuotientSplit (Centered.AmbientCharge.labelRows z thirdHead) G ∧
      (∀ j, box (axis 0) (Y j) (z (ticketEval j)) ∈ sameRaw roster next address y z) ∧
      ∀ j, pair (vecMul (Y j) F) (vecMul (z (ticketEval j)) G)=
        pair (axis (seatAxis j)) (axis (⟨9,by decide⟩ : Fin 39)) := by
  let E : Fin 79 ⊕ Fin 39 ≃ Fin 118 := finSumFinEquiv
  obtain ⟨p,hp,hpart⟩ := literal_slot09_index_third E
  let z : ListOf 593 118 := fun i j => p (i,j)
  let G := (polyHead E (markRows thirdHead)).map (eval p)
  have hq : QuotientSplit (Centered.AmbientCharge.labelRows z thirdHead) G := by
    let U : Matrix (Fin 79) (Fin 118) ℂ := (markRows thirdHead).map (eval p)
    have he : G = literalHeadQuotient E U :=
      eval_polyHead (s:=79) (b:=118) (V:=RawVar 593 118) p E (markRows thirdHead)
    have hZ : U = Centered.AmbientCharge.labelRows z thirdHead := by
      ext i j
      change eval p (rawPoly (thirdHead i) j) = p (thirdHead i,j)
      simp only [rawPoly,eval_X]
    have hU : (pivotBlock E U).det ≠ 0 := hp.trans_ne one_ne_zero
    exact (congrArg₂ (fun (A : Matrix (Fin 79) (Fin 118) ℂ) (B : Matrix (Fin 118) (Fin 39) ℂ) => QuotientSplit A B) hZ he.symm).mp
      (literalHeadQuotient_split (s:=79) (b:=118) E U hU)
  have hz (j : Repair ⊕ Fin 12) : vecMul (z (ticketEval j)) G=axis (⟨9,by decide⟩ : Fin 39) := by
    have H := hpart j
    simp only [slot09ThirdRow,rawPoly,eval_X] at H
    change vecMul (z (receiptOutside (physicalOccupancy (ticketOfIndex j)))) G=_ at H
    have hh : receiptOutside (physicalOccupancy (ticketOfIndex j))=ticketEval j :=
      ticketEval_readback j
    rwa [hh] at H
  obtain ⟨y,F,Y,hF,ho,hpair⟩ := actual_seat09 z G (⟨9,by decide⟩ : Fin 39) hz
  exact ⟨y,z,F,G,Y,hF,hq,ho,hpair⟩

#print axioms actual_pilot_nested_seat09
end
end RectangularH3.SmallWide.Split161.Pilot09
