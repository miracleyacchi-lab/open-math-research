import FinitePostDPExecutableBridge2039
import FiniteOldGuard2039

/-! SOURCE ONLY: the two EXISTING 13×21 literal-formula candidates.
    Future kernel proofs must decide the ACTUAL ORIGINAL TwoLite40.accept,
    not a copied numeric approximation or the planning roster. Failure of
    either literal proof means this module is unaccepted. No search or scans. -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039

/-- Local explicit Decidable construction on the original selected Prop.
    Original Flow38 source uses the same unfold/infer_instance pattern.
    Noncomputable annotation avoids demanding LCNF of proof-only imports;
    the two literals below must be checked by Lean's KERNEL reduction. -/
private noncomputable def twoLiteDec2039 (a b t : Nat) : Decidable (TwoLite40.accept a b t) := by
  unfold TwoLite40.accept u5OriginalRealTwoPacketSeatsDec26
  dsimp only
  infer_instance

theorem twoLite13x21_152_actual2039 : TwoLite40.accept 13 21 8 :=
  @of_decide_eq_true _ (twoLiteDec2039 13 21 8) (by decide +kernel)

theorem twoLite13x21_154_actual2039 : TwoLite40.accept 13 21 9 :=
  @of_decide_eq_true _ (twoLiteDec2039 13 21 9) (by decide +kernel)

/-- Only these two literals are proposed, not any other width or rank. -/
def twoLite13x21OldHit2039 (x : RankRow2039) : Bool :=
  decide (x.a=13 ∧ x.b=21 ∧ (x.r=152 ∨ x.r=154))

theorem twoLite13x21OldSound2039 : ∀x, twoLite13x21OldHit2039 x=true →
    ¬ExactRowGuard2039 PostDPFA2039 x := by
  intro x hit guard
  unfold twoLite13x21OldHit2039 at hit
  obtain ⟨ha,hb,hr⟩ := of_decide_eq_true hit
  have pre : box1160 done1161 pendingFA x.a x.b x.r := guard.1.1.1
  apply fa_pre_no_twoLite2039 pre
  rw [←rankHighNumeric_eq2039,←LNumeric_eq2039,ha,hb]
  rcases hr with h|h
  · rw [h]
    exact twoLite13x21_152_actual2039
  · rw [h]
    exact twoLite13x21_154_actual2039

#print axioms twoLite13x21_152_actual2039
#print axioms twoLite13x21_154_actual2039
#print axioms twoLite13x21OldSound2039
end RectangularH3.DotFiniteNarrow2039
