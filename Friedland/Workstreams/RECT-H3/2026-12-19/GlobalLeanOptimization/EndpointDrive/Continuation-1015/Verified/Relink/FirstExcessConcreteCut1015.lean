import P43RankTopScope1015
namespace RectangularH3.Backwards107
theorem four_6_13_short_hit1015 : fourFirstExcessShortHit1015 4 6 13 := by unfold fourFirstExcessShortHit1015; decide +kernel
theorem four_6_13_not_p42_scope1015 : ¬scopeAfterFourFirstExcessShort1015 4 6 13 := by
  intro hp
  exact hp.2.2 four_6_13_short_hit1015
theorem five_17_60_first_excess_hit1015 : fiveFirstExcessHit1015 5 17 60 := by unfold fiveFirstExcessHit1015; decide +kernel
theorem five_17_60_not_p41_scope1015 : ¬scopeAfterFiveFirstExcess1015 5 17 60 := by
  intro hp
  exact hp.2.2 five_17_60_first_excess_hit1015
#print axioms four_6_13_short_hit1015
#print axioms four_6_13_not_p42_scope1015
#print axioms five_17_60_first_excess_hit1015
#print axioms five_17_60_not_p41_scope1015
end RectangularH3.Backwards107
