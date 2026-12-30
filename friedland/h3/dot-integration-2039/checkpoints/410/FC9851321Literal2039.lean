import FC985SuppliedExactFA2039

/-! SOURCE ONLY. Eight preexisting frozen FA W13×21 supplied positive interval
    witnesses. Each literal must later reduce in kernel, once, under the
    independently proved exact original equality and window transport.
    No evaluation or acceptance has occurred when preparing this source. -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039

theorem fc9851321_195_literal2039 : FC985Numeric.suppliedHit2039 ⟨13,21,195⟩ ⟨4,67,78⟩=true := by
  decide +kernel

theorem fc9851321_196_literal2039 : FC985Numeric.suppliedHit2039 ⟨13,21,196⟩ ⟨4,67,77⟩=true := by
  decide +kernel

theorem fc9851321_201_literal2039 : FC985Numeric.suppliedHit2039 ⟨13,21,201⟩ ⟨4,67,72⟩=true := by
  decide +kernel

theorem fc9851321_202_literal2039 : FC985Numeric.suppliedHit2039 ⟨13,21,202⟩ ⟨4,67,71⟩=true := by
  decide +kernel

theorem fc9851321_203_literal2039 : FC985Numeric.suppliedHit2039 ⟨13,21,203⟩ ⟨4,67,70⟩=true := by
  decide +kernel

theorem fc9851321_204_literal2039 : FC985Numeric.suppliedHit2039 ⟨13,21,204⟩ ⟨4,67,69⟩=true := by
  decide +kernel

theorem fc9851321_205_literal2039 : FC985Numeric.suppliedHit2039 ⟨13,21,205⟩ ⟨4,67,68⟩=true := by
  decide +kernel

theorem fc9851321_206_literal2039 : FC985Numeric.suppliedHit2039 ⟨13,21,206⟩ ⟨4,67,67⟩=true := by
  decide +kernel

/-- Cheap exact finite lookup. Only a positive on one of these eight keys
    can be used; the literal kernel proof is the sole soundness certificate. -/
def fc9851321OldHit2039 (x : RankRow2039) : Bool :=
  decide (x.a=13 ∧ x.b=21 ∧ (x.r=195 ∨ x.r=196 ∨ x.r=201 ∨ x.r=202 ∨ x.r=203 ∨ x.r=204 ∨ x.r=205 ∨ x.r=206))

theorem fc9851321OldSound2039 : ∀x, fc9851321OldHit2039 x=true →
    ¬ExactRowGuard2039 PostDPFA2039 x := by
  rintro ⟨a,b,r⟩ hit
  change decide (a=13 ∧ b=21 ∧ (r=195 ∨ r=196 ∨ r=201 ∨ r=202 ∨ r=203 ∨ r=204 ∨ r=205 ∨ r=206))=true at hit
  obtain ⟨ha,hb,hr⟩ := of_decide_eq_true hit
  subst a
  subst b
  rcases hr with h|h|h|h|h|h|h|h
  · subst r
    exact fc985Supplied_oldSoundA2039 ⟨13,21,195⟩ ⟨4,67,78⟩ fc9851321_195_literal2039
  · subst r
    exact fc985Supplied_oldSoundA2039 ⟨13,21,196⟩ ⟨4,67,77⟩ fc9851321_196_literal2039
  · subst r
    exact fc985Supplied_oldSoundA2039 ⟨13,21,201⟩ ⟨4,67,72⟩ fc9851321_201_literal2039
  · subst r
    exact fc985Supplied_oldSoundA2039 ⟨13,21,202⟩ ⟨4,67,71⟩ fc9851321_202_literal2039
  · subst r
    exact fc985Supplied_oldSoundA2039 ⟨13,21,203⟩ ⟨4,67,70⟩ fc9851321_203_literal2039
  · subst r
    exact fc985Supplied_oldSoundA2039 ⟨13,21,204⟩ ⟨4,67,69⟩ fc9851321_204_literal2039
  · subst r
    exact fc985Supplied_oldSoundA2039 ⟨13,21,205⟩ ⟨4,67,68⟩ fc9851321_205_literal2039
  · subst r
    exact fc985Supplied_oldSoundA2039 ⟨13,21,206⟩ ⟨4,67,67⟩ fc9851321_206_literal2039

#print axioms fc9851321_195_literal2039
#print axioms fc9851321_196_literal2039
#print axioms fc9851321_201_literal2039
#print axioms fc9851321_202_literal2039
#print axioms fc9851321_203_literal2039
#print axioms fc9851321_204_literal2039
#print axioms fc9851321_205_literal2039
#print axioms fc9851321_206_literal2039
#print axioms fc9851321OldSound2039
end RectangularH3.DotFiniteNarrow2039
