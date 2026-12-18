import SplitFullThirdSegments163
import SplitPilotActualSeat161

namespace RectangularH3.SmallWide.Split163
open RectangularH3.Packet RectangularH3.Packet.Star
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split160.Pilot09
open RectangularH3.SmallWide.Split161.Pilot09
open Matrix MvPolynomial
noncomputable section

/-- Keep any common full receiver-0 third assignment unchanged, while
realizing the 27 genuine middle rows of the nested pilot seat 09.
This conditional form can be used with independent middle-rank
nonzero minors for other seats on the same fixed third coordinates. -/
theorem actual_nested09_of_full_segmented_third
    (z : ListOf 593 118) (G : Matrix (Fin 118) (Fin 39) ℂ)
    (hfull : ∀ t : Exterior roster next 0,
      vecMul (z t.val) G=axis (thirdAssigned 0 t.val)) :
    ∃ (y : ListOf 593 66) (F : Matrix (Fin 66) (Fin 27) ℂ)
      (Y : (Repair ⊕ Fin 12) → Coords 66),
      QuotientSplit (head0 y) F ∧
      (∀ j, box (axis 0) (Y j) (z (ticketEval j)) ∈ sameRaw roster next address y z) ∧
      ∀ j, pair (vecMul (Y j) F) (vecMul (z (ticketEval j)) G) =
        pair (axis (seatAxis j)) (axis (⟨9,by decide⟩ : Fin 39)) := by
  apply actual_seat09 z G (⟨9,by decide⟩ : Fin 39)
  intro j
  have hh := hfull (slot09Exterior j)
  change vecMul (z (receiptOutside (physicalOccupancy (ticketOfIndex j)))) G =
    axis (thirdAssigned 0 (receiptOutside (physicalOccupancy (ticketOfIndex j)))) at hh
  rw [segmented_slot09_exact] at hh
  have he : receiptOutside (physicalOccupancy (ticketOfIndex j))=ticketEval j :=
    ticketEval_readback j
  rwa [he] at hh

/-- Instantiate the conditional result at one fixed literal polynomial
chart. Its quotient and full third placement are retained, rather than
discarded after obtaining the nested seat. No claim is made about
simultaneous middle rank at a second seat. -/
theorem actual_nested09_with_full_receiver0_third
    (E : Fin 79 ⊕ Fin 39 ≃ Fin 118) :
    ∃ p : RawVar 593 118 → ℂ,
      let z : ListOf 593 118 := fun i j => p (i,j)
      let G := (polyHead E (markRows thirdHead)).map (eval p)
      (pivotBlock E ((markRows (b:=118) thirdHead).map (eval p))).det=1 ∧
      QuotientSplit (Centered.AmbientCharge.labelRows z thirdHead) G ∧
      (∀ t : Exterior roster next 0,
        vecMul (z t.val) G=axis (thirdAssigned 0 t.val)) ∧
      ∃ (y : ListOf 593 66) (F : Matrix (Fin 66) (Fin 27) ℂ)
        (Y : (Repair ⊕ Fin 12) → Coords 66),
        QuotientSplit (head0 y) F ∧
        (∀ j, box (axis 0) (Y j) (z (ticketEval j)) ∈ sameRaw roster next address y z) ∧
        ∀ j, pair (vecMul (Y j) F) (vecMul (z (ticketEval j)) G) =
          pair (axis (seatAxis j)) (axis (⟨9,by decide⟩ : Fin 39)) := by
  obtain ⟨p,hp,hfull,_⟩ := receiver0_full_third_with_slot09 E
  let z : ListOf 593 118 := fun i j => p (i,j)
  let G := (polyHead E (markRows thirdHead)).map (eval p)
  have hQ : QuotientSplit (Centered.AmbientCharge.labelRows z thirdHead) G := by
    let U : Matrix (Fin 79) (Fin 118) ℂ := (markRows thirdHead).map (eval p)
    have he : G=literalHeadQuotient E U :=
      eval_polyHead (s:=79) (b:=118) (V:=RawVar 593 118) p E (markRows thirdHead)
    have hz : U=Centered.AmbientCharge.labelRows z thirdHead := by
      ext i j
      change eval p (rawPoly (thirdHead i) j)=p (thirdHead i,j)
      simp only [rawPoly,eval_X]
    have hU : (pivotBlock E U).det≠0 := hp.trans_ne one_ne_zero
    exact (congrArg₂ (fun (A : Matrix (Fin 79) (Fin 118) ℂ)
        (B : Matrix (Fin 118) (Fin 39) ℂ) => QuotientSplit A B) hz he.symm).mp
      (literalHeadQuotient_split (s:=79) (b:=118) E U hU)
  exact ⟨p,hp,hQ,hfull,actual_nested09_of_full_segmented_third z G hfull⟩

#print axioms actual_nested09_of_full_segmented_third
#print axioms actual_nested09_with_full_receiver0_third
end
end RectangularH3.SmallWide.Split163

