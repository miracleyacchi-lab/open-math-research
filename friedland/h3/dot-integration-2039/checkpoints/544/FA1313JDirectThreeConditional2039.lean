import FinitePostDPGenericGridProducer2039

/-! SOURCE ONLY proof-level literal three-root adapter, all geometry proofs
are explicit parameters. No import of broad old JDirect, delta or paid logic.
Only exact highest endpoints; the same accepted original PostDPFA scope and
all seven guards remain in the actual ExactGridRowCover result. -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039.FA1313JDirectThree2039
open RectangularH3.DotFiniteCoverage2039

def params2039 (i : Fin 3) : Nat × Nat × Nat × Nat :=
  if i.val=0 then (13,13,29,93) else if i.val=1 then (13,13,30,94) else (13,13,31,96)

def key2039 : GridProducerKey2039 (Fin 3) :=
  ⟨fun i=>(params2039 i).1,fun i=>(params2039 i).2.1,
   fun i=>(params2039 i).2.2.1,fun i=>(params2039 i).2.2.2⟩

def valid2039 (i : Fin 3) : Prop :=
  GridSpan (key2039.a i) (key2039.b i) (key2039.c i) (key2039.r i)

theorem allValid_of_three2039
    (h93 : GridSpan 13 13 29 93) (h94 : GridSpan 13 13 30 94)
    (h96 : GridSpan 13 13 31 96) : ∀ i : Fin 3, valid2039 i := by
  intro i
  by_cases h0 : i.val=0
  · simpa [valid2039,key2039,params2039,h0] using h93
  by_cases h1 : i.val=1
  · simpa [valid2039,key2039,params2039,h0,h1] using h94
  · simpa [valid2039,key2039,params2039,h0,h1] using h96

def lookup2039 (x : RankRow2039) : Option (Fin 3) :=
  if x.a=13 ∧ x.b=13 then
    (if x.r=93 then some ⟨0,by decide⟩ else
     if x.r=94 then some ⟨1,by decide⟩ else
     if x.r=96 then some ⟨2,by decide⟩ else none)
  else none

/-- This is a proof adapter, not a new geometry hypothesis: callers supply
exact original accepted GridSpan roots. `gridProducerKeyCheck2039` checks
literal a,b,r and original cHigh via the accepted rankHighNumeric_eq2039.
No residual membership is inferred. -/
noncomputable def paidRecord_of_three2039
    (h93 : GridSpan 13 13 29 93) (h94 : GridSpan 13 13 30 94)
    (h96 : GridSpan 13 13 31 96) : GridPaidSoundChecker2039 PostDPFA2039 :=
  gridProducerRosterPaidRecord2039 key2039 valid2039 (fun _ h=>h)
    (fun i : Fin 3=>i) lookup2039 (allValid_of_three2039 h93 h94 h96)

#print axioms allValid_of_three2039
#print axioms paidRecord_of_three2039
end RectangularH3.DotFiniteNarrow2039.FA1313JDirectThree2039
