import SplitPilotRawChart161
import SplitOrdinary161

namespace RectangularH3.SmallWide.Split161.Pilot09
open RectangularH3.Packet RectangularH3.Packet.Star RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split160.Pilot09 RectangularH3.SmallWide.Split161
open Matrix
noncomputable section

def ticketEval : (Repair ⊕ Fin 12) → Fin 593 :=
  Sum.elim (fun _ => lab roster donor evalLabel) completion

def ticketMiddle (E : Fin (66-m (next donor)) ⊕ Fin 14 ≃ Fin (m donor))
    (y : ListOf 593 66) (H : Matrix (Fin 66) (Fin (66-m (next donor))) ℂ) :
    (Repair ⊕ Fin 12) → Coords 66 :=
  Sum.elim (fun j => vecMul (repairCoeffs E (labels y (lab roster donor)*H) j) (labels y (lab roster donor)))
    (fun j => y (completion j))

/-- The complete first nested seat, on one actual raw middle/third
configuration: each of the 27 rows is in the genuine limiting space
and its projection equals a distinct middle axis times the fixed third
axis. This is one seat, not a full receiver. -/
theorem actual_seat09
    (z : ListOf 593 118) (G : Matrix (Fin 118) (Fin 39) ℂ)
    (s : Fin 39)
    (hz : ∀ j, vecMul (z (ticketEval j)) G=axis s) :
    ∃ (y : ListOf 593 66) (F : Matrix (Fin 66) (Fin 27) ℂ)
      (Y : (Repair ⊕ Fin 12) → Coords 66),
      QuotientSplit (head0 y) F ∧
      (∀ j, box (axis 0) (Y j) (z (ticketEval j)) ∈ sameRaw roster next address y z) ∧
      ∀ j, pair (vecMul (Y j) F) (vecMul (z (ticketEval j)) G)=pair (axis (seatAxis j)) (axis s) := by
  obtain ⟨E₁,E₂,E,y,hE,hH,hF,hseed,hrepair,hcomplete⟩ := pilot_exact_middle_chart
  let H := literalHeadQuotient E₁ (head14 y)
  let F := literalHeadQuotient E₂ (head0 y)
  let Y := ticketMiddle E y H
  have hd : ((labels y (lab roster donor)*H).submatrix (inPart E) id).det ≠ 0 := by
    change ((owner13 y*literalHeadQuotient E₁ (head14 y)).submatrix (inPart E) id).det≠0
    rw [hseed]
    exact seed_det (inPart E)
  have ho := pilot_actual_repair y z H hH E hE hd
  refine ⟨y,F,Y,hF,?_,?_⟩
  · rintro (j|j)
    · rcases j with j|j
      · have hr : Y (.inl (.inl j))=y (lab roster donor (unit j)) := by
          change vecMul (Pi.single (unit j) 1) (labels y (lab roster donor))=_
          rw [Matrix.single_one_vecMul]
          rfl
        rw [hr]
        fin_cases j
        · exact ordinary_split_row _ _ _ _ _ _ _ _ _
        · exact ho.2
      · exact ho.1 j
    · exact ordinary_split_row _ _ _ _ _ _ _ _ _
  · intro j
    rw [hz]
    rcases j with j|j
    · exact congrArg (fun u => pair u (axis s)) (hrepair j)
    · exact congrArg (fun u => pair u (axis s)) (hcomplete j)

#print axioms actual_seat09
end
end RectangularH3.SmallWide.Split161.Pilot09
