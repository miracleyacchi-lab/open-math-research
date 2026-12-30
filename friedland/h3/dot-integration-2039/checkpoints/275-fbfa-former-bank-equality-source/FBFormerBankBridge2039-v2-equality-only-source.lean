import FBFormerBankNumeric2039
import FinitePostDPScanVEquality2039
import FBFormerCheckedSmallBridge2039
import FinitePostDPDone1161Consumer2039

/-! SOURCE-ONLY. Exact selected original arithmetic positive guard
    connector; no allPlanV, new paid cut, or roster inference.
    Requires only Four's actual equality-only scanV bridge and accepted
    CheckedSmall rank identities; no Hall gate or allPlanV import. -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039

theorem formerAfter_eq2039 : FormerBankNumeric.after = Bank29.after := rfl
theorem formerR101_eq2039 : FormerBankNumeric.R101 = Bank29.R101 := rfl
theorem formerB101_eq2039 : FormerBankNumeric.B101 = Bank29.B101 := rfl
theorem formerCheck101_eq2039 : FormerBankNumeric.check101 = Bank29.check101 := rfl
theorem formerCheck103_eq2039 : FormerBankNumeric.check103 = Upper.Move.check103 := rfl

/-- Original window identifies r exactly; no rounded rank is substituted. -/
theorem formerExpectedHigh_eq2039 {a b r : Nat} (w : literalFiniteWindow0031 a b r) :
    expected a b (smallRankHigh0225 a b r) = r := by
  exact formerCheckedExpected_eq2039 w

theorem formerAcceptsV_eq2039 (x : RankRow2039) (j t : Nat)
    (w : literalFiniteWindow0031 x.a x.b x.r) :
    FormerBankNumeric.acceptsV x.a x.b (rankHighNumeric2039 x.a x.b x.r) x.r j t =
      Upper.Ridge.WideV24.acceptsV x.a x.b (smallRankHigh0225 x.a x.b x.r) j t := by
  have er := formerExpectedHigh_eq2039 w
  have de := formerCheckedDeficit_eq2039 w
  unfold FormerBankNumeric.acceptsV Upper.Ridge.WideV24.acceptsV
  dsimp only
  rw [LNumeric_eq2039,rankHighNumeric_eq2039,formerCheck101_eq2039,
    formerCheck103_eq2039,wideScanNumeric_eq2039,de,er]

theorem formerAcceptsV_done11612039 (x : RankRow2039)
    (hit : FormerBankNumeric.acceptsVRow2039 x=true)
    (w : literalFiniteWindow0031 x.a x.b x.r) :
    done1161 x.a x.b (smallRankHigh0225 x.a x.b x.r) := by
  unfold FormerBankNumeric.acceptsVRow2039 at hit
  obtain ⟨j,_,hj⟩ := List.any_eq_true.mp hit
  obtain ⟨t,_,ht⟩ := List.any_eq_true.mp hj
  exact .inl (.inr (.inl ⟨j,t,(formerAcceptsV_eq2039 x j t w).symm.trans ht⟩))

theorem formerAcceptsV_oldSoundA2039 :
    ∀ x, FormerBankNumeric.acceptsVRow2039 x=true → ¬ExactRowGuard2039 PostDPFA2039 x :=
  done1161_oldCheckSoundA2039 FormerBankNumeric.acceptsVRow2039 formerAcceptsV_done11612039

theorem formerAcceptsV_oldSoundB2039 :
    ∀ x, FormerBankNumeric.acceptsVRow2039 x=true → ¬ExactRowGuard2039 PostDPFB2039 x :=
  done1161_oldCheckSoundB2039 FormerBankNumeric.acceptsVRow2039 formerAcceptsV_done11612039

/-- at1126 retains the ORIGINAL scan705 Boolean, not merely the formula
    approximated by old clipped candidate arithmetic. -/
theorem formerAt1126_hit2039 (x : RankRow2039) (j : Nat)
    (w : literalFiniteWindow0031 x.a x.b x.r)
    (num : FormerBankNumeric.at1126MarkNumeric2039 x.a x.b
      (rankHighNumeric2039 x.a x.b x.r) x.r j=true)
    (scan : Upper.Ridge.scan705 (L x.a x.b) (deficit x.a x.b (smallRankHigh0225 x.a x.b x.r))
      (smallRankHigh0225 x.a x.b x.r) (expected x.a x.b (smallRankHigh0225 x.a x.b x.r)) j=true) :
    Upper.Ridge.at1126 x.a x.b (smallRankHigh0225 x.a x.b x.r) j=true := by
  have er := formerExpectedHigh_eq2039 w
  have de := formerCheckedDeficit_eq2039 w
  unfold FormerBankNumeric.at1126MarkNumeric2039 at num
  dsimp only at num
  rw [LNumeric_eq2039,rankHighNumeric_eq2039,formerCheck101_eq2039,formerCheck103_eq2039] at num
  obtain ⟨arith,mark⟩ := (Bool.and_eq_true _ _).mp num
  unfold Upper.Ridge.at1126
  dsimp only
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨?_,?_⟩
  · apply (Bool.and_eq_true _ _).mpr
    refine ⟨?_,scan⟩
    rw [de,er]
    exact arith
  · rw [de]
    exact mark

theorem formerAt1126_paid11272039
    (scan : Nat → Nat → Nat → Nat → Nat → Bool)
    (sound : ∀ l e c r j, scan l e c r j=true → Upper.Ridge.scan705 l e c r j=true)
    (x : RankRow2039) (hit : FormerBankNumeric.at1126Row2039 scan x=true)
    (w : literalFiniteWindow0031 x.a x.b x.r) :
    paid1127 x.a x.b (smallRankHigh0225 x.a x.b x.r) := by
  unfold FormerBankNumeric.at1126Row2039 at hit
  obtain ⟨j,_,hj⟩ := List.any_eq_true.mp hit
  obtain ⟨num,sw⟩ := (Bool.and_eq_true _ _).mp hj
  have s := sound _ _ _ _ _ sw
  rw [LNumeric_eq2039,rankHighNumeric_eq2039] at s
  have er := formerExpectedHigh_eq2039 w
  have de := formerCheckedDeficit_eq2039 w
  refine .inr ⟨j,formerAt1126_hit2039 x j w num ?_⟩
  rw [de,er]
  exact s

theorem postFA_paid1127_excludes2039 {x : RankRow2039}
    (hit : paid1127 x.a x.b (smallRankHigh0225 x.a x.b x.r)) :
    ¬ExactRowGuard2039 PostDPFA2039 x := by
  intro guard
  have pre : pendingFA x.a x.b x.r := guard.1.1.1.1
  exact pre.2 hit

theorem postFB_paid1127_excludes2039 {x : RankRow2039}
    (hit : paid1127 x.a x.b (smallRankHigh0225 x.a x.b x.r)) :
    ¬ExactRowGuard2039 PostDPFB2039 x := by
  intro guard
  have pre : pendingFB x.a x.b x.r := guard.1.1.1.1
  exact pre.2 hit

theorem formerAt1126_oldSoundA2039
    (scan : Nat → Nat → Nat → Nat → Nat → Bool)
    (sound : ∀ l e c r j, scan l e c r j=true → Upper.Ridge.scan705 l e c r j=true) :
    ∀ x, FormerBankNumeric.at1126Row2039 scan x=true → ¬ExactRowGuard2039 PostDPFA2039 x := by
  intro x hit guard
  exact postFA_paid1127_excludes2039 (formerAt1126_paid11272039 scan sound x hit guard.2.1) guard

theorem formerAt1126_oldSoundB2039
    (scan : Nat → Nat → Nat → Nat → Nat → Bool)
    (sound : ∀ l e c r j, scan l e c r j=true → Upper.Ridge.scan705 l e c r j=true) :
    ∀ x, FormerBankNumeric.at1126Row2039 scan x=true → ¬ExactRowGuard2039 PostDPFB2039 x := by
  intro x hit guard
  exact postFB_paid1127_excludes2039 (formerAt1126_paid11272039 scan sound x hit guard.2.1) guard

#print axioms formerAfter_eq2039
#print axioms formerR101_eq2039
#print axioms formerB101_eq2039
#print axioms formerCheck101_eq2039
#print axioms formerCheck103_eq2039
#print axioms formerExpectedHigh_eq2039
#print axioms formerAcceptsV_eq2039
#print axioms formerAcceptsV_done11612039
#print axioms formerAcceptsV_oldSoundA2039
#print axioms formerAcceptsV_oldSoundB2039
#print axioms formerAt1126_hit2039
#print axioms formerAt1126_paid11272039
#print axioms postFA_paid1127_excludes2039
#print axioms postFB_paid1127_excludes2039
#print axioms formerAt1126_oldSoundA2039
#print axioms formerAt1126_oldSoundB2039
end RectangularH3.DotFiniteNarrow2039
