import FAOldGuideV1_2039

open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039

noncomputable local instance (a b E j : Nat) : Decidable (Bank29.Feasible a b E j) := by
  unfold Bank29.Feasible
  dsimp only
  infer_instance

noncomputable local instance (E l c k W : Nat) : Decidable (Bank29.Ends E l c k W) := by
  unfold Bank29.Ends Bank29.Flat
  dsimp only
  infer_instance

noncomputable local instance (a b c r k : Nat) : Decidable (Bank29.Test a b c r k) := by
  unfold Bank29.Test
  dsimp only
  infer_instance

noncomputable local instance (E c r w B : Nat) : Decidable (V24U2.twoTests E c r w B) := by
  unfold V24U2.twoTests
  dsimp only
  infer_instance

noncomputable local instance (E c r w B lo hi : Nat) :
    Decidable (V24U2.bounded E c r w B lo hi) := by
  unfold V24U2.bounded
  dsimp only
  infer_instance

noncomputable local instance (a l E c r k w : Nat) :
    Decidable (V24U2.cut a l E c r k w) := by
  unfold V24U2.cut
  dsimp only
  infer_instance

noncomputable local instance (a b c r k : Nat) : Decidable (V24U2.Test a b c r k) := by
  unfold V24U2.Test
  dsimp only
  infer_instance

private noncomputable def faBank89Dec2039 (a b c j : Nat) :
    Decidable (Bank29.Accept89 a b c j) := by
  unfold Bank29.Accept89
  infer_instance

noncomputable def faBank89Hit2039 (x : RankRow2039) (j : Nat) : Bool :=
  @decide _ (faBank89Dec2039 x.a x.b (rankHighNumeric2039 x.a x.b x.r) j)

theorem faBank89Hit_sound2039 (x : RankRow2039) (j : Nat)
    (hit : faBank89Hit2039 x j=true) :
    ¬ ExactRowGuard2039 PostDPFA2039 x := by
  have paid : Bank29.Accept89 x.a x.b (rankHighNumeric2039 x.a x.b x.r) j :=
    @of_decide_eq_true _ (faBank89Dec2039 x.a x.b (rankHighNumeric2039 x.a x.b x.r) j) hit
  rw [rankHighNumeric_eq2039] at paid
  exact postFA_paid985_excludes2039 (.inr ⟨j,paid⟩)

inductive FAOldGuideExt2039 where
  | old (p : FAOldGuide2039)
  | by89 (j : Nat)

abbrev FAOldGuideExtLookup2039 := RankRow2039 → Option FAOldGuideExt2039

noncomputable def faOldGuideExtCheck2039 (x : RankRow2039) : FAOldGuideExt2039 → Bool
  | .old p => faOldGuideCheck2039 x p
  | .by89 j => faBank89Hit2039 x j

theorem faOldGuideExtCheckSound2039 (x : RankRow2039) (p : FAOldGuideExt2039)
    (h : faOldGuideExtCheck2039 x p=true) :
    ¬ ExactRowGuard2039 PostDPFA2039 x := by
  cases p with
  | old p => exact faOldGuideCheckSound2039 x p h
  | by89 j => exact faBank89Hit_sound2039 x j h

noncomputable def faOldGuideExtHit2039 (lookup : FAOldGuideExtLookup2039)
    (x : RankRow2039) : Bool :=
  match lookup x with
  | none => false
  | some p => faOldGuideExtCheck2039 x p

theorem faOldGuideExtHit_sound2039 (lookup : FAOldGuideExtLookup2039) :
    ∀ x, faOldGuideExtHit2039 lookup x=true → ¬ ExactRowGuard2039 PostDPFA2039 x := by
  intro x h
  cases e : lookup x with
  | none => simp [faOldGuideExtHit2039,e] at h
  | some p =>
    exact faOldGuideExtCheckSound2039 x p (by simpa only [faOldGuideExtHit2039,e] using h)

noncomputable def faOldGuideExtBand2039 (lookup : FAOldGuideExtLookup2039)
    (dp : ExecutableDPWitness2039) (a b lo hi : Nat)
    (ok : rankBandCheck2039 oldArithmeticNumeric2039 (faOldGuideExtHit2039 lookup)
      faOldGuideNoPaid2039 dp a b lo hi=true) : RankBandProof2039 PostDPFA2039 a b :=
  rankBandProofA2039 (faOldGuideExtHit2039 lookup) faOldGuideNoPaid2039 dp a b lo hi
    (faOldGuideExtHit_sound2039 lookup) faOldGuideNoPaid_sound2039 ok

#print axioms faBank89Hit_sound2039
#print axioms faOldGuideExtCheckSound2039
#print axioms faOldGuideExtHit_sound2039
#print axioms faOldGuideExtBand2039
end RectangularH3.DotFiniteNarrow2039
