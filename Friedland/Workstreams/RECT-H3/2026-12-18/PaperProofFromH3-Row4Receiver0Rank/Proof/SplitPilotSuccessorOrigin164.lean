import SplitPilotNested2527_164
import SplitOrdinary161
import SplitCoreIndex159

namespace RectangularH3.SmallWide.Split164.Pilot2527
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split153 RectangularH3.SmallWide.Split154
open RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split158.Pilot
open RectangularH3.SmallWide.Split159.Pilot RectangularH3.SmallWide.Split161
noncomputable section

def tail13Eval (t : Fin 3) : Fin 15 := ⟨11+t.val,by have := t.isLt; omega⟩
def eval13 (t : Fin 3) : Fin (m (13:Fin 15)) := succRow (tail13Eval t)

theorem eval13_raw (t : Fin 3) : (lab roster 13 (eval13 t)).val=549+t.val := by
  change (roster ⟨13,eval13 t⟩).val=_
  rw [roster_number]
  change 513+(25+(11+t.val))=549+t.val
  omega

theorem paint13_plain (j : Fin 15) : paint 13 (succRow j)=0 := by
  fin_cases j <;> decide +kernel

/-- All fifteen successor units are actual rows: one ordinary row and
the fourteen trailing-plain derivative rows of the evaluation ticket.
Only the one actual complementary charge minor is required per seat. -/
theorem successor13_ticket_origin (t : Fin 3)
    (y : ListOf 593 66) (z : ListOf 593 118)
    (H : Matrix (Fin 66) (Fin 26) ℂ)
    (hH : QuotientSplit (labels y (lab roster 14)) H) :
    ∃ E : Fin 26 ⊕ Fin 14 ≃ Fin 40,
      (∀ k, outPart E k=succRow ((tail13Eval t).succAbove k)) ∧
      (((owner13 y*H).submatrix (inPart E) id).det≠0 →
        ∀ j : Fin 15, box (axis 0) (owner13 y (succRow j)) (z (lab roster 13 (eval13 t))) ∈
          sameRaw roster next address y z) := by
  have hord : StrictMono (fun l : Fin (m (13:Fin 15)) => (roster ⟨13,l⟩).val) := by
    intro i j hij
    change (roster ⟨13,i⟩).val<(roster ⟨13,j⟩).val
    rw [roster_number,roster_number]
    exact Nat.add_lt_add_left hij _
  obtain ⟨E,hE,hi,ht,hcov⟩ :=
    literal_core_selection roster core tails paint 13 (s:=26) (d:=14) (p:=14) (base:=25)
      (by decide) (by decide) (by decide) (Or.inr ⟨by decide,by decide⟩) hord (tail13Eval t)
  have hE' (k : Fin 14) : outPart E k=succRow ((tail13Eval t).succAbove k) := hE k
  refine ⟨E,hE',fun hb j => ?_⟩
  by_cases hj : j=tail13Eval t
  · subst j
    exact ordinary_split_row _ _ _ _ _ _ _ _ _
  · obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq hj
    have he : outPart E k=succRow j := (hE' k).trans (congrArg succRow hk)
    have hp : paint 13 (outPart E k)=0 := he ▸ paint13_plain j
    have hI : address.ink (lab roster 13 (eval13 t))=axis 0 := by
      change (withSplitAddress roster core tails paint).ink (roster ⟨13,eval13 t⟩)=_
      rw [split_paint_at]
      exact congrArg axis (paint13_plain (tail13Eval t))
    have ha : coreRoleFrom roster address 13 (eval13 t) (outPart E k)=
      .core (roster ⟨13,outPart E k⟩).val (axis 0) := by
      rw [← hp]
      exact ht k
    have hrow := literal_selected_core roster next address y z 13 (eval13 t) H hH E k hb
      (roster ⟨13,outPart E k⟩).val (axis 0) hi ha (hcov k)
    simp only [hI,ite_self] at hrow
    change box (axis 0) (owner13 y (outPart E k)) (z (lab roster 13 (eval13 t))) ∈ _ at hrow
    rwa [he] at hrow

#print axioms successor13_ticket_origin
end
end RectangularH3.SmallWide.Split164.Pilot2527
