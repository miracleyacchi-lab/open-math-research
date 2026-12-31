import FinitePostDPRankBandProof2039
import FBFormerHardBridge2039
import FBFormerFlowBridge2039
import FBFormerRidgeScanBridge2039
import FC985SuppliedExactFA2039
import FiniteOldGuard2039
import FBFAWidthProofMetadata2039

open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039

inductive FAOldGuide2039 where
  | hard
  | flow
  | bank (j t : Nat)
  | ridge (j : Nat)
  | fc985 (j lo hi : Nat)
  | twoLite

private noncomputable def faOldGuideTwoLiteDec2039 (a b t : Nat) :
    Decidable (TwoLite40.accept a b t) := by
  unfold TwoLite40.accept u5OriginalRealTwoPacketSeatsDec26
  dsimp only
  infer_instance

noncomputable def faOldGuideCheck2039 (x : RankRow2039) : FAOldGuide2039 → Bool
  | .hard => FormerHardNumeric.hit2039 x
  | .flow => FormerFlowNumeric.hit2039 x
  | .bank j t =>
      FormerBankNumeric.acceptsV x.a x.b (rankHighNumeric2039 x.a x.b x.r) x.r j t
  | .ridge j =>
      FormerBankNumeric.at1126MarkNumeric2039 x.a x.b
        (rankHighNumeric2039 x.a x.b x.r) x.r j &&
      FormerRidgeNumeric.scan705 (LNumeric2039 x.a x.b) (x.a*x.b-x.r)
        (rankHighNumeric2039 x.a x.b x.r) x.r j
  | .fc985 j lo hi => FC985Numeric.suppliedHit2039 x ⟨j,lo,hi⟩
  | .twoLite =>
      @decide _ (faOldGuideTwoLiteDec2039 x.a x.b
        (rankHighNumeric2039 x.a x.b x.r-LNumeric2039 x.a x.b))

theorem faOldGuideCheckSound2039 (x : RankRow2039) (p : FAOldGuide2039)
    (h : faOldGuideCheck2039 x p=true) :
    ¬ExactRowGuard2039 PostDPFA2039 x := by
  cases p with
  | hard => exact formerHard_oldSound2039 x h
  | flow => exact formerFlow_oldSoundA2039 x h
  | bank j t =>
    intro guard
    have pre : box1160 done1161 pendingFA x.a x.b x.r := guard.1.1.1
    exact pre_no_acceptsV2039 (j:=j) (t:=t) pre
      ((formerAcceptsV_eq2039 x j t guard.2.1).symm.trans h)
  | ridge j =>
    intro guard
    have win := guard.2.1
    change (FormerBankNumeric.at1126MarkNumeric2039 x.a x.b
      (rankHighNumeric2039 x.a x.b x.r) x.r j &&
      FormerRidgeNumeric.scan705 (LNumeric2039 x.a x.b) (x.a*x.b-x.r)
        (rankHighNumeric2039 x.a x.b x.r) x.r j)=true at h
    obtain ⟨num,sw⟩ := (Bool.and_eq_true _ _).mp h
    have scan := formerRidgeScan_sound2039 _ _ _ _ _ sw
    rw [LNumeric_eq2039,rankHighNumeric_eq2039] at scan
    have atHit := formerAt1126_hit2039 x j win num (by
      rw [formerCheckedDeficit_eq2039 win,formerExpectedHigh_eq2039 win]
      exact scan)
    exact postFA_paid1127_excludes2039 (.inr ⟨j,atHit⟩) guard
  | fc985 j lo hi =>
    exact fc985Supplied_oldSoundA2039 x ⟨j,lo,hi⟩ h
  | twoLite =>
    intro guard
    have pre : box1160 done1161 pendingFA x.a x.b x.r := guard.1.1.1
    have paid : TwoLite40.accept x.a x.b
        (rankHighNumeric2039 x.a x.b x.r-LNumeric2039 x.a x.b) :=
      @of_decide_eq_true _ (faOldGuideTwoLiteDec2039 x.a x.b
        (rankHighNumeric2039 x.a x.b x.r-LNumeric2039 x.a x.b)) h
    rw [rankHighNumeric_eq2039,LNumeric_eq2039] at paid
    exact fa_pre_no_twoLite2039 pre paid

abbrev FAOldGuideLookup2039 := RankRow2039 → Option FAOldGuide2039

noncomputable def faOldGuideHit2039 (lookup : FAOldGuideLookup2039)
    (x : RankRow2039) : Bool :=
  match lookup x with
  | none => false
  | some p => faOldGuideCheck2039 x p

theorem faOldGuideHit_sound2039 (lookup : FAOldGuideLookup2039) :
    ∀ x, faOldGuideHit2039 lookup x=true → ¬ExactRowGuard2039 PostDPFA2039 x := by
  intro x h
  cases e : lookup x with
  | none => simp [faOldGuideHit2039,e] at h
  | some p =>
    exact faOldGuideCheckSound2039 x p (by simpa only [faOldGuideHit2039,e] using h)

def faOldGuideNoPaid2039 (_ : RankRow2039) : Bool := false

theorem faOldGuideNoPaid_sound2039 :
    ∀ x, faOldGuideNoPaid2039 x=true → ExactGridRowCover2039 PostDPFA2039 x := by
  intro _ h
  simp [faOldGuideNoPaid2039] at h

noncomputable def faOldGuideBand2039 (lookup : FAOldGuideLookup2039)
    (dp : ExecutableDPWitness2039) (a b lo hi : Nat)
    (ok : rankBandCheck2039 oldArithmeticNumeric2039 (faOldGuideHit2039 lookup)
      faOldGuideNoPaid2039 dp a b lo hi=true) : RankBandProof2039 PostDPFA2039 a b :=
  rankBandProofA2039 (faOldGuideHit2039 lookup) faOldGuideNoPaid2039 dp a b lo hi
    (faOldGuideHit_sound2039 lookup) faOldGuideNoPaid_sound2039 ok

#print axioms faOldGuideCheckSound2039
#print axioms faOldGuideHit_sound2039
#print axioms faOldGuideNoPaid_sound2039
#print axioms faOldGuideBand2039
end RectangularH3.DotFiniteNarrow2039
