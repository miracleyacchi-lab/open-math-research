import SelectedActualFAJDirectLowStage0022039
import FinitePostDPGenericGridProducer2039

/-! Exact original j13 direct singleton. No old rank/check recalculation,
no FA membership assumption, no new geometry. The accepted generic adapter
matches literal a,b,r and actual original cHigh before giving the cover. -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039.FA1313JDirect93ActualPaid2039
open RectangularH3.DotFiniteCoverage2039

def key2039 : GridProducerKey2039 Unit :=
  ⟨fun _ => 13, fun _ => 13, fun _ => 29, fun _ => 93⟩

def valid2039 (_ : Unit) : Prop := GridSpan 13 13 29 93

def lookup932039 (x : RankRow2039) : Option (Fin 1) :=
  if x.a=13 ∧ x.b=13 ∧ x.r=93 then some ⟨0, by decide⟩ else none

/-- Same original unconditional GridSpan, now sound for the literal highest
endpoint of the actual seven-guard PostDPFA row. -/
theorem rowCover932039 : ExactGridRowCover2039 PostDPFA2039 ⟨13,13,93⟩ :=
  gridProducerRow_exactGrid2039 key2039 valid2039 (fun _ h => h)
    () (by decide) FACombo.j13

noncomputable def paid932039 : GridPaidSoundChecker2039 PostDPFA2039 :=
  gridProducerRosterPaidRecord2039 key2039 valid2039 (fun _ h => h)
    (fun _ : Fin 1 => ()) lookup932039 (fun _ => FACombo.j13)

#print axioms FACombo.j13
#print axioms rowCover932039
#print axioms paid932039
end RectangularH3.DotFiniteNarrow2039.FA1313JDirect93ActualPaid2039
