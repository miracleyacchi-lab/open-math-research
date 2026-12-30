import FBFormerCheckedSmallNumeric2039
import FBFormerCheckedProjection2039
import FinitePostDPExecutableBridge2039

/-! SOURCE-ONLY exact positive original scalar gates.
    Each branch yields a genuine FormerCheckedHit2039 at cHigh, and then
    contradiction from original PostDP guard. No existing geometry proof
    is replayed. False checker leaves row unresolved. -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039

theorem formerCheckedExpected_eq2039 {a b r : Nat}
    (w : literalFiniteWindow0031 a b r) :
    expected a b (smallRankHigh0225 a b r)=r := by
  obtain ⟨ha,ab,hr,rb,interval,_,_,_⟩ := w
  exact (direct_rank_top_window0711 ha ab hr rb interval).2

theorem formerCheckedDeficit_eq2039 {a b r : Nat}
    (w : literalFiniteWindow0031 a b r) :
    deficit a b (smallRankHigh0225 a b r)=a*b-r := by
  unfold deficit
  rw [formerCheckedExpected_eq2039 w]

theorem formerCheckedLosses_eq2039 :
    FormerCheckedNumeric.losses = V24Central.losses := rfl

theorem formerCheckedAdapt_eq2039 :
    FormerCheckedNumeric.adapt = Checked47.adapt := by
  funext a b c r
  unfold FormerCheckedNumeric.adapt Checked47.adapt
  dsimp only
  rw [LNumeric_eq2039,formerCheckedLosses_eq2039]

theorem formerCheckedSpread_sound2039 (x : RankRow2039) (e : Nat)
    (w : literalFiniteWindow0031 x.a x.b x.r)
    (h : FormerCheckedNumeric.spreadFits x.a x.b
      (smallRankHigh0225 x.a x.b x.r) x.r e) :
    Spread46.Fits x.a x.b (smallRankHigh0225 x.a x.b x.r) e := by
  unfold FormerCheckedNumeric.spreadFits at h
  unfold Spread46.Fits
  dsimp only at h ⊢
  rw [LNumeric_eq2039] at h
  rw [formerCheckedExpected_eq2039 w,formerCheckedDeficit_eq2039 w]
  exact h

theorem formerCheckedMiddle_sound2039 (x : RankRow2039)
    (w : literalFiniteWindow0031 x.a x.b x.r)
    (h : FormerCheckedNumeric.middleTwo x.a x.b
      (smallRankHigh0225 x.a x.b x.r) x.r) :
    Checked48.middleTwo48 x.a x.b (smallRankHigh0225 x.a x.b x.r) := by
  unfold FormerCheckedNumeric.middleTwo at h
  unfold Checked48.middleTwo48
  rw [LNumeric_eq2039] at h
  rw [formerCheckedExpected_eq2039 w]
  exact h

theorem formerCheckedExtra_sound2039 (x : RankRow2039)
    (w : literalFiniteWindow0031 x.a x.b x.r)
    (h : FormerCheckedNumeric.extra59 x.a x.b x.r) :
    Checked59Root.extra x.a x.b (smallRankHigh0225 x.a x.b x.r) := by
  unfold Checked59Root.extra
  dsimp only
  rw [formerCheckedExpected_eq2039 w]
  exact ⟨rfl,h⟩

theorem formerCheckedSmallHit_sound2039 (x : RankRow2039)
    (w : literalFiniteWindow0031 x.a x.b x.r)
    (h : FormerCheckedNumeric.hit2039 x=true) : FormerCheckedHit2039 x := by
  unfold FormerCheckedNumeric.hit2039 at h
  dsimp only at h
  rw [rankHighNumeric_eq2039] at h
  rcases (Bool.or_eq_true _ _).mp h with h|h
  · have er := formerCheckedDeficit_eq2039 w
    rcases of_decide_eq_true h with p|p
    · have hit := formerCheckedSpread_sound2039 x (x.a*x.b-x.r) w p
      have pay : Checked47.paid x.a x.b (smallRankHigh0225 x.a x.b x.r) :=
        .inr (.inr (.inl (by rw [er]; exact hit)))
      exact .inr (.inl pay)
    · have hit := formerCheckedSpread_sound2039 x (x.a*x.b-x.r+1) w p
      have pay : Checked47.paid x.a x.b (smallRankHigh0225 x.a x.b x.r) :=
        .inr (.inr (.inr (by rw [er]; exact hit)))
      exact .inr (.inl pay)
  rcases (Bool.or_eq_true _ _).mp h with h|h
  · have p := of_decide_eq_true h
    rw [formerCheckedAdapt_eq2039] at p
    have three : Checked47.threeWays x.a x.b (smallRankHigh0225 x.a x.b x.r) := by
      unfold Checked47.threeWays
      rw [formerCheckedExpected_eq2039 w]
      exact p
    have pay : Checked48.physical x.a x.b (smallRankHigh0225 x.a x.b x.r) :=
      .inr (.inl three)
    exact .inr (.inr (.inl pay))
  rcases (Bool.or_eq_true _ _).mp h with h|h
  · have mid := formerCheckedMiddle_sound2039 x w (of_decide_eq_true h)
    have bank : Checked48.bank x.a x.b (smallRankHigh0225 x.a x.b x.r) :=
      .inr (.inr (.inr (.inr mid)))
    have pay : Checked48.physical x.a x.b (smallRankHigh0225 x.a x.b x.r) :=
      .inl bank
    exact .inr (.inr (.inl pay))
  have ext := formerCheckedExtra_sound2039 x w (of_decide_eq_true h)
  have pay : Checked59Root.paid x.a x.b (smallRankHigh0225 x.a x.b x.r) :=
    .inr (.inl ext)
  exact .inr (.inr (.inr (.inr (.inr (.inr pay)))))

theorem formerCheckedSmall_oldSoundA2039 :
    ∀ x, FormerCheckedNumeric.hit2039 x=true → ¬ExactRowGuard2039 PostDPFA2039 x := by
  intro x h g
  exact postFA_checkedHit_excludes2039 (formerCheckedSmallHit_sound2039 x g.2.1 h) g

theorem formerCheckedSmall_oldSoundB2039 :
    ∀ x, FormerCheckedNumeric.hit2039 x=true → ¬ExactRowGuard2039 PostDPFB2039 x := by
  intro x h g
  exact postFB_checkedHit_excludes2039 (formerCheckedSmallHit_sound2039 x g.2.1 h) g

#print axioms formerCheckedExpected_eq2039
#print axioms formerCheckedDeficit_eq2039
#print axioms formerCheckedLosses_eq2039
#print axioms formerCheckedAdapt_eq2039
#print axioms formerCheckedSpread_sound2039
#print axioms formerCheckedMiddle_sound2039
#print axioms formerCheckedExtra_sound2039
#print axioms formerCheckedSmallHit_sound2039
#print axioms formerCheckedSmall_oldSoundA2039
#print axioms formerCheckedSmall_oldSoundB2039
end RectangularH3.DotFiniteNarrow2039
