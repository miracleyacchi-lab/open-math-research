import Five812CutP380853
import X2_132053P29Actual0853
namespace RectangularH3.Backwards107

/-- The only ancestor exclusion not handled by this suffix is the old
grouped packet gate. Its negation is explicit, not postulated. -/
theorem x2_132053_p39_from_p29_of_no_grouped0853
    (h29 : Strict 13 20 53 ∧ scopeAfterActiveShift0338 13 20 53 ∧
      Cap scopeAfterActiveShift0338 13 20 53)
    (hG : ¬activeGroupedHit0411 13 20 53) :
    Strict 13 20 53 ∧ scopeAfterFive8120853 13 20 53 ∧
      Cap scopeAfterFive8120853 13 20 53 := by
  obtain ⟨hs,hp,hcap⟩ := h29
  have h30 : scopeAfterGroupedShift0411 13 20 53 := ⟨hp,hcap,hG⟩
  have hc (P : Scope) : Cap P 13 20 53 := fun _ _=>by decide +kernel
  have h31n : ¬fiveBottomOddHit0411 13 20 53 := by rintro ⟨m,_,ha,_,_⟩;omega
  have h31 : scopeAfterOddFiveBottom0411 13 20 53 := ⟨h30,hc _,h31n⟩
  have h32n : ¬fiveBottomEvenHit0411 13 20 53 := by rintro ⟨m,_,ha,_,_⟩;omega
  have h32 : scopeAfterEvenFiveBottom0450 13 20 53 := ⟨h31,hc _,h32n⟩
  have h33n : ¬fiveGapTwoOddHit0534 13 20 53 := by rintro ⟨m,_,ha,_,_⟩;omega
  have h33 : scopeAfterGapTwoOdd0534 13 20 53 := ⟨h32,hc _,h33n⟩
  have hr : expected 13 20 53=165 := by decide +kernel
  have h34n : ¬thirdG9FullRankTopHit0615 13 20 53 := by
    rintro ⟨_,_,t,ht,ha,hg,_⟩
    have he : t=6 := by omega
    subst t
    norm_num [deficit,L,hr] at hg
  have h34 : scopeAfterG9FullRankTop0615 13 20 53 := ⟨h33,hc _,h34n⟩
  have h35n : ¬fiveGapTwoEvenHit0615 13 20 53 := by rintro ⟨m,_,ha,_,_⟩;omega
  have h35 : scopeAfterGapTwoEven0615 13 20 53 := ⟨h34,hc _,h35n⟩
  have h36n : ¬seven7717Hit0711 13 20 53 := by unfold seven7717Hit0711;omega
  have h36 : scopeAfterSeven77170711 13 20 53 := ⟨h35,hc _,h36n⟩
  have h37n : ¬five1014Hit0812 13 20 53 := by unfold five1014Hit0812;omega
  have h37 : scopeAfterFive10140812 13 20 53 := ⟨h36,hc _,h37n⟩
  have h38n : ¬five1216Hit0853 13 20 53 := by unfold five1216Hit0853;omega
  have h38 : scopeAfterFive12160853 13 20 53 := ⟨h37,hc _,h38n⟩
  have h39n : ¬five812Hit0853 13 20 53 := by unfold five812Hit0853;omega
  exact ⟨hs,⟨h38,hc _,h39n⟩,hc _⟩

/-- The precise remaining membership test for this proved GridSpan
candidate: every current ancestor except the old grouped predicate has
been discharged, in the actual P39 scope. -/
theorem x2_132053_p39_live_iff_no_grouped0853 :
    (Strict 13 20 53 ∧ scopeAfterFive8120853 13 20 53 ∧
      Cap scopeAfterFive8120853 13 20 53) ↔
        ¬ activeGroupedHit0411 13 20 53 := by
  constructor
  · intro h
    have h38 : scopeAfterFive12160853 13 20 53 := h.2.1.1
    have h37 : scopeAfterFive10140812 13 20 53 := h38.1
    have h36 : scopeAfterSeven77170711 13 20 53 := h37.1
    have h35 : scopeAfterGapTwoEven0615 13 20 53 := h36.1
    have h34 : scopeAfterG9FullRankTop0615 13 20 53 := h35.1
    have h33 : scopeAfterGapTwoOdd0534 13 20 53 := h34.1
    have h32 : scopeAfterEvenFiveBottom0450 13 20 53 := h33.1
    have h31 : scopeAfterOddFiveBottom0411 13 20 53 := h32.1
    have h30 : scopeAfterGroupedShift0411 13 20 53 := h31.1
    exact h30.2.2
  · exact x2_132053_p39_from_p29_of_no_grouped0853 x2_132053_actual_p29_live0853

#print axioms x2_132053_p39_live_iff_no_grouped0853
#print axioms x2_132053_p39_from_p29_of_no_grouped0853
end RectangularH3.Backwards107
