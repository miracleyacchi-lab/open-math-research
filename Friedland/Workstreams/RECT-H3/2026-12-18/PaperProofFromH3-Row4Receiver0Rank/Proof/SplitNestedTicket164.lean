import SplitThirdSegments163

namespace RectangularH3.SmallWide.Split164
open RectangularH3.SmallWide.Split158.Pilot
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split163
noncomputable section

/-- First branch: six owner-13 seats 8--13. Second: three owner-12
seats 25--27, each also carrying a plain owner-13 ticket. -/
abbrev NestedSeat := Fin 6 ⊕ Fin 3

def nestedSlot : NestedSeat → Fin 39
  | .inl u => ⟨8+u.val,by have := u.isLt; omega⟩
  | .inr v => ⟨25+v.val,by have := v.isLt; omega⟩

def combOwner : NestedSeat → Fin 15
  | .inl _ => 13
  | .inr _ => 12

def combEval : NestedSeat → Fin 593
  | .inl u => ⟨528+u.val,by have := u.isLt; omega⟩
  | .inr v => ⟨495+v.val,by have := v.isLt; omega⟩

def killedCount : NestedSeat → ℕ
  | .inl u => u.val
  | .inr v => 7+v.val

def deliveredCount : NestedSeat → ℕ
  | .inl u => u.val
  | .inr v => v.val

def combinationCount : NestedSeat → ℕ
  | .inl u => 14-u.val
  | .inr v => 6-v.val

def successorCount : NestedSeat → ℕ
  | .inl _ => 0
  | .inr _ => 15

def completionCount : NestedSeat → ℕ
  | .inl _ => 12
  | .inr _ => 5

abbrev Repair (s : NestedSeat) := Fin (deliveredCount s+1) ⊕ Fin (combinationCount s)
abbrev Ticket (s : NestedSeat) := (Repair s ⊕ Fin (successorCount s)) ⊕ Fin (completionCount s)

def ticketAxes (s : NestedSeat) : Ticket s ≃ Fin 27 :=
  ((Equiv.sumCongr
    ((Equiv.sumCongr
      (finSumFinEquiv : Repair s ≃ Fin ((deliveredCount s+1)+combinationCount s))
      (Equiv.refl (Fin (successorCount s)))).trans finSumFinEquiv)
    (Equiv.refl (Fin (completionCount s)))).trans finSumFinEquiv).trans
    (finCongr (by
      rcases s with u|v
      · have := u.isLt
        simp only [deliveredCount,combinationCount,successorCount,completionCount]
        omega
      · have := v.isLt
        simp only [deliveredCount,combinationCount,successorCount,completionCount]
        omega))

theorem ticket_card (s : NestedSeat) : Fintype.card (Ticket s)=27 :=
  (Fintype.card_congr (ticketAxes s)).trans (Fintype.card_fin 27)

def completionMark : (s : NestedSeat) → Fin (completionCount s) → Fin 593
  | .inl u,j => ⟨135+12*u.val+j.val,by
      have hu := u.isLt
      have hj := j.isLt
      change j.val<12 at hj
      omega⟩
  | .inr v,j => ⟨385+5*v.val+j.val,by
      have hv := v.isLt
      have hj := j.isLt
      change j.val<5 at hj
      omega⟩

def successorEval : (s : NestedSeat) → Fin (successorCount s) → Fin 593
  | .inl _,j => Fin.elim0 j
  | .inr v,_ => ⟨549+v.val,by have := v.isLt; omega⟩

def ticketThird (s : NestedSeat) : Ticket s → Fin 593 :=
  Sum.elim (Sum.elim (fun _ => combEval s) (successorEval s)) (completionMark s)

/-- Order of the existing middle proofs: ascending in owner 13,
descending in owner 12. In owner 13 the ordinary evaluation is last;
in owner 12 it is first. This does not change the third mark. -/
def repairUnitMiddle : (s : NestedSeat) → Fin (deliveredCount s+1) → Fin 593
  | .inl u,j => ⟨528+j.val,by
      have hu := u.isLt
      have hj := j.isLt
      change j.val<u.val+1 at hj
      omega⟩
  | .inr v,j => ⟨495+v.val-j.val,by
      have hv := v.isLt
      omega⟩

/-- All killed earlier kernel slots, not merely delivered pure rows.
In particular the owner-12 branch begins at 488, not 495. -/
def killedEarlierMark : (s : NestedSeat) → Fin (killedCount s) → Fin 593
  | .inl u,j => ⟨528+j.val,by
      have hu := u.isLt
      have hj := j.isLt
      change j.val<u.val at hj
      omega⟩
  | .inr v,j => ⟨488+j.val,by
      have hv := v.isLt
      have hj := j.isLt
      change j.val<7+v.val at hj
      omega⟩

/-- Ascending in the physical trailing-plain packet [538,553).
For every entry, the third factor is successorEval, not this value. -/
def successorMiddle : (s : NestedSeat) → Fin (successorCount s) → Fin 593
  | .inl _,j => Fin.elim0 j
  | .inr _,j => ⟨538+j.val,by
      have hj := j.isLt
      change j.val<15 at hj
      omega⟩

/-- A combination has no fictitious single raw middle label. -/
def ticketMiddleLabel (s : NestedSeat) : Ticket s → Option (Fin 593) :=
  Sum.elim (Sum.elim (Sum.elim (fun j => some (repairUnitMiddle s j)) (fun _ => none))
    (fun j => some (successorMiddle s j))) (fun j => some (completionMark s j))

theorem ticket_eval_readback (s : NestedSeat) (j : Ticket s) :
    ticketThird s j =
      Sum.elim (Sum.elim (fun _ : Repair s => combEval s) (successorEval s))
        (completionMark s) j := rfl

theorem helper_ticket_third_range (s : NestedSeat) (j : Ticket s) :
    39≤(ticketThird s j).val ∧ (ticketThird s j).val<553 := by
  rcases s with u|v <;> rcases j with (j|j)|j
  · have h := u.isLt
    change 39≤528+u.val ∧ 528+u.val<553
    omega
  · exact Fin.elim0 j
  · have h := u.isLt
    have hj := j.isLt
    change j.val<12 at hj
    change 39≤135+12*u.val+j.val ∧ 135+12*u.val+j.val<553
    omega
  · have h := v.isLt
    change 39≤495+v.val ∧ 495+v.val<553
    omega
  · have h := v.isLt
    change 39≤549+v.val ∧ 549+v.val<553
    omega
  · have h := v.isLt
    have hj := j.isLt
    change j.val<5 at hj
    change 39≤385+5*v.val+j.val ∧ 385+5*v.val+j.val<553
    omega

/-- Any exact raw mark in the interior physical owner range is exterior
to receiver 0's two cyclic heads. -/
theorem raw_nested_exterior (j : Fin 593) (hlo : 39≤j.val) (hhi : j.val<553) :
    (roster.symm j).1≠(0:Fin 15) ∧ (roster.symm j).1≠next.symm 0 := by
  let u := roster.symm j
  have hu : (roster u).val=j.val := congrArg Fin.val (roster.apply_symm_apply j)
  have hh : p u.1+u.2.val=j.val := (roster_number u.1 u.2).symm.trans hu
  have hwidth := u.2.isLt
  constructor
  · intro h
    change u.1=0 at h
    rw [congrArg p h] at hh
    have hwidth0 : u.2.val<39 := lt_of_lt_of_eq hwidth (congrArg m h)
    change 0+u.2.val=j.val at hh
    omega
  · intro h
    change u.1=next.symm 0 at h
    have h14 : next.symm (0:Fin 15)=(14:Fin 15) := by decide +kernel
    rw [congrArg p (h.trans h14)] at hh
    change 553+u.2.val=j.val at hh
    omega

def ticketExterior (s : NestedSeat) (j : Ticket s) : Exterior roster next 0 :=
  ⟨ticketThird s j,raw_nested_exterior (ticketThird s j) (helper_ticket_third_range s j).1
    (helper_ticket_third_range s j).2⟩

#print axioms ticket_card
#print axioms ticket_eval_readback
#print axioms raw_nested_exterior
end
end RectangularH3.SmallWide.Split164

