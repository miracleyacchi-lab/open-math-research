import FinitePostDPGenericGridProducer2039

/-! SOURCE ONLY. Proposed lookup from an exact existing manifest.
No candidate membership, row validation, GridSpan, or local .all asserted
by this generator. Every actual proof still needs strict/type/K. -/
open RectangularH3 RectangularH3.Backwards107
open RectangularH3.DotFiniteCoverage2039 RectangularH3.DotFiniteNarrow2039
namespace FAScalarBool1451Rows0000N0012039Lookup2039

def lookup2039 (x : RankRow2039) : Option (Fin 1) :=
  match x.a, x.b, x.r with
  | 13, 13, 101 => some ⟨0, by decide⟩
  | _, _, _ => none

universe u
def proposedPaidRecord2039 {T : Type u} {B : Scope}
    (key : GridProducerKey2039 T) (valid : T → Prop)
    (produce : ∀F,valid F→GridSpan (key.a F) (key.b F) (key.c F) (key.r F))
    (rows : Fin 1 → T) (all_valid : ∀i,valid (rows i)) : GridPaidSoundChecker2039 B :=
  gridProducerRosterPaidRecord2039 key valid produce rows lookup2039 all_valid

#print axioms proposedPaidRecord2039
end FAScalarBool1451Rows0000N0012039Lookup2039
