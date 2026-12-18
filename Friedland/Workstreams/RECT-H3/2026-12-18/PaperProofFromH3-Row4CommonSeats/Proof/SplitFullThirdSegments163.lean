import SplitThirdSegments163
import SplitPilotSlot09Bind161

namespace RectangularH3.SmallWide.Split163
open RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split160.Pilot09
open Matrix MvPolynomial
noncomputable section

abbrev dThird (g : Fin 15) := m g+m (next.symm g)

def segmentedHead (g : Fin 15) : Fin (dThird g) ↪ Fin 593 :=
  ⟨cyclicThirdLabel97 roster next g,
    cyclic_third_labels_inj97 roster next noFixed g⟩

theorem segmented_head_disj (g : Fin 15) (i : Fin (dThird g))
    (u : Exterior roster next g) :
    segmentedHead g i≠u.val := by
  intro h
  change cyclicThirdLabel97 roster next g i=u.val at h
  unfold cyclicThirdLabel97 at h
  cases hi : (finSumFinEquiv (m:=m g) (n:=m (next.symm g))).symm i with
  | inl j =>
    rw [hi] at h
    change roster ⟨g,j⟩=u.val at h
    exact u.property.1 (by rw [←h,roster.symm_apply_apply])
  | inr j =>
    rw [hi] at h
    change roster ⟨next.symm g,j⟩=u.val at h
    exact u.property.2 (by rw [←h,roster.symm_apply_apply])

/-- Every outside raw marking of a receiver uses its assigned digit on
one common original third tuple, while the literal shared polynomial
third quotient keeps its 79-type factored head, with determinant one.
This is full third placement, not the much later receiver-rank claim. -/
theorem full_segmented_third (g : Fin 15)
    (E : Fin (dThird g) ⊕ Fin (width g) ≃ Fin 118) :
    ∃ p : RawVar 593 118 → ℂ,
      (pivotBlock E ((markRows (b:=118) (segmentedHead g)).map (eval p))).det=1 ∧
      ∀ t : Exterior roster next g,
        vecMul (fun j => p (t.val,j))
          ((polyHead E (markRows (segmentedHead g))).map (eval p)) =
        axis (thirdAssigned g t.val) := by
  let outside : Exterior roster next g ↪ Fin 593 := ⟨Subtype.val,Subtype.val_injective⟩
  exact specialize_fixed_seats (r:=593) (c:=118) (d:=dThird g)
    E (segmentedHead g) outside (segmented_head_disj g) (fun t => thirdAssigned g t.val)

private theorem completion_assigned09 (j : Fin 12) :
    thirdAssigned 0 (completion j)=(⟨9,by decide⟩ : Fin (width 0)) := by
  fin_cases j <;> decide +kernel

private theorem repair_assigned09 :
    thirdAssigned 0 (lab roster donor evalLabel)=(⟨9,by decide⟩ : Fin (width 0)) := by
  apply Fin.ext
  change (thirdDigit 0 (roster ⟨donor,evalLabel⟩)) % width 0=9
  have hl : (roster ⟨donor,evalLabel⟩ : Fin 593)=⟨529,by decide⟩ :=
    Fin.ext literal_physical_labels.1
  rw [hl]
  decide +kernel

/-- All 27 row tickets have the correct seat number under the entire
receiver-0 placement. The grouping of 15 shared labels versus twelve
distinct labels is the checked physical ticket grouping, not another
slot witness. -/
theorem segmented_slot09_exact (j : Slot09Index) :
    thirdAssigned 0 (receiptOutside (physicalOccupancy (ticketOfIndex j))) =
      (⟨9,by decide⟩ : Fin 39) := by
  rw [ticketEval_readback]
  cases j with
  | inl j => exact repair_assigned09
  | inr j => exact completion_assigned09 j

def slot09Exterior (j : Slot09Index) : Exterior roster next 0 :=
  ⟨receiptOutside (physicalOccupancy (ticketOfIndex j)),by
    change (roster.symm (roster (receiptOwner (physicalOccupancy (ticketOfIndex j))))).1≠0 ∧
      (roster.symm (roster (receiptOwner (physicalOccupancy (ticketOfIndex j))))).1≠next.symm 0
    rw [roster.symm_apply_apply]
    exact receipt_owner_exterior _⟩

/-- The old seat-09 proof uses this same third chart for receiver zero,
so later slot compositions do not discard or reassign these marks. -/
theorem receiver0_full_third_with_slot09 (E : Fin 79 ⊕ Fin 39 ≃ Fin 118) :
    ∃ p : RawVar 593 118 → ℂ,
      (pivotBlock E ((markRows (b:=118) thirdHead).map (eval p))).det=1 ∧
      (∀ t : Exterior roster next 0,
        vecMul (fun j => p (t.val,j))
          ((polyHead E (markRows thirdHead)).map (eval p)) =
        axis (thirdAssigned 0 t.val)) ∧
      ∀ j : Slot09Index,
        vecMul (fun l => eval p (slot09ThirdRow (ticketOfIndex j) l))
          ((polyHead E (markRows thirdHead)).map (eval p))=axis (⟨9,by decide⟩ : Fin 39) := by
  obtain ⟨p,hp,h₀⟩ := full_segmented_third 0 E
  refine ⟨p,hp,h₀,fun j => ?_⟩
  have h := h₀ (slot09Exterior j)
  change vecMul (fun l => p (receiptOutside (physicalOccupancy (ticketOfIndex j)),l))
    ((polyHead E (markRows thirdHead)).map (eval p)) =
    axis (thirdAssigned 0 (receiptOutside (physicalOccupancy (ticketOfIndex j)))) at h
  rw [segmented_slot09_exact] at h
  simp only [slot09ThirdRow,rawPoly,eval_X]
  exact h

#print axioms full_segmented_third
#print axioms segmented_slot09_exact
#print axioms receiver0_full_third_with_slot09
end
end RectangularH3.SmallWide.Split163

