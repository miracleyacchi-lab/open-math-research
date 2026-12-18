import SplitNestedTicket164
import SplitFullThirdSegments163

namespace RectangularH3.SmallWide.Split164
open RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158.Pilot
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split160.Pilot09
open RectangularH3.SmallWide.Split163
open Matrix MvPolynomial
noncomputable section

/-- An exhaustive physical occupancy prescription for just the nine
nested slots. The other 30 slots keep their independent assignment. -/
def nestedOccupancy : NestedSeat → ℕ → Prop
  | .inl u,l => l=528+u.val ∨ (135+12*u.val≤l ∧ l<147+12*u.val)
  | .inr v,l => l=495+v.val ∨ l=549+v.val ∨ (385+5*v.val≤l ∧ l<390+5*v.val)

private def nestedPlan (l : ℕ) : ℕ :=
  if 528≤l ∧ l<534 then 8+(l-528) else
  if 135≤l ∧ l<207 then 8+(l-135)/12 else
  if 495≤l ∧ l<498 then 25+(l-495) else
  if 549≤l ∧ l<552 then 25+(l-549) else
  if 385≤l ∧ l<400 then 25+(l-385)/5 else 39

private def onlyNested (s : ℕ) : ℕ :=
  if (8≤s ∧ s≤13) ∨ (25≤s ∧ s≤27) then s else 39

private def blockAssigned (b : Fin 38) (u : Fin 16) : ℕ :=
  (thirdBlocks 0)[b.val]! / 64 ^ u.val % 64 % 39

/-- Each physical block is compared once; no 9-by-593 repeated scan
and no full-string UTF-8 reduction enters the kernel calculation. -/
private theorem nested_block_exact (b : Fin 38) : ∀ u : Fin 16,
    onlyNested (blockAssigned b u) = nestedPlan (16*b.val+u.val) := by
  fin_cases b <;> decide +kernel

private theorem selected_plan (s : NestedSeat) (l : ℕ) :
    nestedPlan l=(nestedSlot s).val ↔ nestedOccupancy s l := by
  rcases s with u|v
  · have hu := u.isLt
    simp only [nestedPlan,nestedSlot,nestedOccupancy]
    repeat' split
    all_goals omega
  · have hv := v.isLt
    simp only [nestedPlan,nestedSlot,nestedOccupancy]
    repeat' split
    all_goals omega

private theorem nested_slot_class (s : NestedSeat) :
    (8≤(nestedSlot s).val ∧ (nestedSlot s).val≤13) ∨
      (25≤(nestedSlot s).val ∧ (nestedSlot s).val≤27) := by
  rcases s with u|v
  · have hu := u.isLt
    change (8≤8+u.val ∧ 8+u.val≤13) ∨ (25≤8+u.val ∧ 8+u.val≤27)
    omega
  · have hv := v.isLt
    change (8≤25+v.val ∧ 25+v.val≤13) ∨ (25≤25+v.val ∧ 25+v.val≤27)
    omega

/-- Exact assignment iff actual occupancy; no spurious mark from a
different ticket or from the old default slots can be read as nested. -/
theorem receiver0_nested_exact_occupancy (s : NestedSeat) (j : Fin 593) :
    thirdAssigned 0 j=nestedSlot s ↔ nestedOccupancy s j.val := by
  let b : Fin 38 := ⟨j.val/16,by have := j.isLt; omega⟩
  let u : Fin 16 := ⟨j.val%16,Nat.mod_lt _ (by decide)⟩
  have he : 16*b.val+u.val=j.val := by
    change 16*(j.val/16)+j.val%16=j.val
    have h := Nat.mod_add_div j.val 16
    omega
  have hb := nested_block_exact b u
  rw [he] at hb
  change onlyNested ((thirdAssigned 0 j).val)=nestedPlan j.val at hb
  have hs := nested_slot_class s
  constructor
  · intro h
    rw [h,onlyNested,if_pos hs] at hb
    exact (selected_plan s j.val).mp hb.symm
  · intro h
    have hp := (selected_plan s j.val).mpr h
    rw [hp] at hb
    unfold onlyNested at hb
    split at hb
    · exact Fin.ext hb
    · have hh := (nestedSlot s).isLt
      omega

theorem nested_ticket_occupied (s : NestedSeat) (j : Ticket s) :
    nestedOccupancy s (ticketThird s j).val := by
  rcases s with u|v <;> rcases j with (j|j)|j
  · exact Or.inl rfl
  · exact Fin.elim0 j
  · right
    have hh := j.isLt
    change j.val<12 at hh
    change 135+12*u.val≤135+12*u.val+j.val ∧ 135+12*u.val+j.val<147+12*u.val
    omega
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · right
    right
    have hh := j.isLt
    change j.val<5 at hh
    change 385+5*v.val≤385+5*v.val+j.val ∧ 385+5*v.val+j.val<390+5*v.val
    omega

theorem nested_ticket_segment_assignment (s : NestedSeat) (j : Ticket s) :
    thirdAssigned 0 (ticketThird s j)=nestedSlot s :=
  (receiver0_nested_exact_occupancy s (ticketThird s j)).mpr (nested_ticket_occupied s j)

/-- May be reused unchanged by a receiver construction using any one
fixed segmented raw third assignment. No middle rank has been used. -/
theorem nested_ticket_third_source
    (z : ListOf 593 118) (G : Matrix (Fin 118) (Fin 39) ℂ)
    (hfull : ∀ t : Exterior roster next 0,vecMul (z t.val) G=axis (thirdAssigned 0 t.val))
    (s : NestedSeat) (j : Ticket s) :
    vecMul (z (ticketThird s j)) G=axis (nestedSlot s) := by
  have h := hfull (ticketExterior s j)
  change vecMul (z (ticketThird s j)) G=axis (thirdAssigned 0 (ticketThird s j)) at h
  rw [nested_ticket_segment_assignment] at h
  exact h

/-- One and the same fixed polynomial third tuple realizes all nine
exact nested seat assignments, with all other exterior placements
retained by hfull. This is only the third half of receiver rank. -/
theorem receiver0_full_third_with_all_nested
    (E : Fin 79 ⊕ Fin 39 ≃ Fin 118) :
    ∃ p : RawVar 593 118 → ℂ,
      let G := (polyHead E (markRows thirdHead)).map (eval p)
      (pivotBlock E ((markRows (b:=118) thirdHead).map (eval p))).det=1 ∧
      (∀ t : Exterior roster next 0,
        vecMul (fun j => p (t.val,j)) G=axis (thirdAssigned 0 t.val)) ∧
      ∀ s : NestedSeat,∀ j : Ticket s,
        vecMul (fun l => p (ticketThird s j,l)) G=axis (nestedSlot s) := by
  obtain ⟨p,hp,hfull,_⟩ := receiver0_full_third_with_slot09 E
  let z : ListOf 593 118 := fun i j => p (i,j)
  let G := (polyHead E (markRows thirdHead)).map (eval p)
  exact ⟨p,hp,hfull,nested_ticket_third_source z G hfull⟩

#print axioms receiver0_nested_exact_occupancy
#print axioms nested_ticket_third_source
#print axioms receiver0_full_third_with_all_nested
end
end RectangularH3.SmallWide.Split164

