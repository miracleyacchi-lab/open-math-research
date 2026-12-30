import SelectedActualFAJDirectLowStage0032039
import FinitePostDPGenericGridProducer2039

/-! Exact original grid_13_13_31_96 direct singleton. No old rank/check recalculation,
no FA membership assumption, no new geometry. The accepted generic adapter
matches literal a,b,r and actual original cHigh before giving the cover. -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039.FA1313JDirect96ActualPaid2039
open RectangularH3.DotFiniteCoverage2039

def key2039 : GridProducerKey2039 Unit :=
  ⟨fun _ => 13, fun _ => 13, fun _ => 31, fun _ => 96⟩

def valid2039 (_ : Unit) : Prop := GridSpan 13 13 31 96

def lookup962039 (x : RankRow2039) : Option (Fin 1) :=
  if x.a=13 ∧ x.b=13 ∧ x.r=96 then some ⟨0, by decide⟩ else none

/-- Same original unconditional GridSpan, now sound for the literal highest
endpoint of the actual seven-guard PostDPFA row. -/
theorem rowCover962039 : ExactGridRowCover2039 PostDPFA2039 ⟨13,13,96⟩ :=
  gridProducerRow_exactGrid2039 key2039 valid2039 (fun _ h => h)
    () (by decide) FACombo.grid_13_13_31_96

noncomputable def paid962039 : GridPaidSoundChecker2039 PostDPFA2039 :=
  gridProducerRosterPaidRecord2039 key2039 valid2039 (fun _ h => h)
    (fun _ : Fin 1 => ()) lookup962039 (fun _ => FACombo.grid_13_13_31_96)

#print axioms FACombo.grid_13_13_31_96
#print axioms rowCover962039
#print axioms paid962039
end RectangularH3.DotFiniteNarrow2039.FA1313JDirect96ActualPaid2039
