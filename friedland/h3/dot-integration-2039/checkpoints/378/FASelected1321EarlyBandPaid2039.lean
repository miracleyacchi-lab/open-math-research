import FASelected1321EightData2039

/-! SOURCE ONLY bounded exact original four row check. No actual validation or
certificate until parent-approved strict/type/K. This uses original pure checker
and actual physical producer; candidate membership alone cannot pay. -/
namespace RectangularH3.DotFiniteNarrow2039.FA1321SelectedEight2039
open RectangularH3.DotFiniteCoverage2039
set_option maxRecDepth 100000
set_option maxHeartbeats 15000000

theorem earlyAllChecked2039 : ∀ i : Fin 4, RectangularH3.FA2039S.ScalarPacketTable2039.Row.check donors (earlyRow2039 i)=true := by
  decide +kernel

theorem earlyAllValid2039 : ∀ i : Fin 4, valid2039 (earlyRow2039 i) :=
  fun i=>RectangularH3.FA2039S.ScalarPacketTable2039.Row.check_sound donors (earlyRow2039 i) (earlyAllChecked2039 i)

def earlyLookup2039 (x : RankRow2039) : Option (Fin 4) :=
  if x.a=13 ∧ x.b=21 then (
    match x.r with
    | 149 => some ⟨0,by decide⟩
    | 150 => some ⟨1,by decide⟩
    | 155 => some ⟨2,by decide⟩
    | 157 => some ⟨3,by decide⟩
    | _ => none)
  else none

noncomputable def earlyPaidRecord2039 : GridPaidSoundChecker2039 PostDPFA2039 :=
  gridProducerRosterPaidRecord2039 key2039 valid2039
    (RectangularH3.FA2039S.ScalarPacketTable2039.grid_of_scalar_row donors)
    earlyRow2039 earlyLookup2039 earlyAllValid2039

#print axioms earlyAllChecked2039
#print axioms earlyAllValid2039
#print axioms earlyPaidRecord2039
end RectangularH3.DotFiniteNarrow2039.FA1321SelectedEight2039
