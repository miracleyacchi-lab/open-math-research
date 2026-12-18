import SplitReceiver1CompactThird168
import SplitReceiver1UnitTable168
import SplitFullThirdSegments163

namespace RectangularH3.SmallWide.Split168
open RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158.Pilot
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split163
open Matrix MvPolynomial
noncomputable section

set_option maxHeartbeats 1000000 in
/-- All 728 raw third marks expand in the literal paired rule order. -/
theorem r1_compact_labels_receipt (s : Fin 28) :
    r1CompactThird.labels s=r1Third s := by
  fin_cases s <;> decide +kernel

theorem r1_compact_slots_receipt (s : Fin 28) :
    r1CompactSlots s=r1Slots s := by
  fin_cases s <;> rfl

theorem r1_compact_mark_receipt (s : Fin 28) (j : Fin 26) :
    (unit1Third s j).val=(r1Third s)[j.val]! := by
  let h : j.val<(r1CompactThird.labels s).length :=
    (r1CompactThird.length_of_check s (r1_third_check s)).symm ▸ j.isLt
  have he := r1_compact_labels_receipt s
  have h' : j.val<(r1Third s).length := he ▸ h
  change (r1CompactThird.labels s)[j.val]'h=(r1Third s)[j.val]!
  exact (List.getElem_of_eq he h).trans (getElem!_pos (r1Third s) j.val h').symm

/-- Conditional form retaining the exact chosen full third tuples, in
the same unit-seat order as r1Slots, r1Middle, and r1Third. -/
theorem r1_unit_third_factor_of_full
    (z : ListOf 593 118) (G : Matrix (Fin 118) (Fin 39) ℂ)
    (hfull : ∀ t : Exterior roster next 1,vecMul (z t.val) G=axis (thirdAssigned 1 t.val))
    (s : Fin 28) (j : Fin 26) : vecMul (z (unit1Third s j)) G=axis (r1Slots s) := by
  rw [← r1_compact_slots_receipt]
  exact unit1_third_of_full z G hfull s j

/-- One common receiver-1 third assignment, retaining all exterior
marks and the fixed head pivot, supplies every unit row's third factor.
No middle-rank or tangent-origin assertion is made here. -/
theorem r1_full_third_with_units (E : Fin 79 ⊕ Fin 39 ≃ Fin 118) :
    ∃ p : RawVar 593 118 → ℂ,
      let G := (polyHead E (markRows (segmentedHead 1))).map (eval p)
      (pivotBlock E ((markRows (b:=118) (segmentedHead 1)).map (eval p))).det=1 ∧
      (∀ t : Exterior roster next 1,
        vecMul (fun j => p (t.val,j)) G=axis (thirdAssigned 1 t.val)) ∧
      ∀ (s : Fin 28) (j : Fin 26),
        vecMul (fun l => p (unit1Third s j,l)) G=axis (r1Slots s) := by
  obtain ⟨p,hp,hfull⟩ := full_segmented_third 1 E
  let z : ListOf 593 118 := fun i j => p (i,j)
  let G := (polyHead E (markRows (segmentedHead 1))).map (eval p)
  exact ⟨p,hp,hfull,r1_unit_third_factor_of_full z G hfull⟩

#print axioms r1_compact_mark_receipt
#print axioms r1_unit_third_factor_of_full
#print axioms r1_full_third_with_units
end
end RectangularH3.SmallWide.Split168

