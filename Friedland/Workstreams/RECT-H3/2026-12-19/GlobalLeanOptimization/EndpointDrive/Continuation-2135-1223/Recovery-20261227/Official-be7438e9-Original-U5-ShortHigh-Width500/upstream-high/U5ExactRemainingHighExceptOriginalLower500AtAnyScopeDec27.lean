import U5ExactHighDegreeBand500OriginalPhysicalGridDec27
namespace RectangularH3.Backwards107.YearEnd
/-- The new veto removes only the exact short-high region independently paid by lower500.
All original ScopeRankTop, Strict, hard and nonhit guards are retained in RootPortFifth198. -/
def U5HighExceptActualWidth500Through37Dec27 (P : Scope) : Scope := fun a b c =>
 U5RealRemainingHighDegreeOnAnyFifthScopeDec26 P a b c ∧ ¬(500≤b ∧ 100*(c-L a b)≤37*b)

theorem fifth_original_high_arm_iff_its_actual_remainder_after_lower500_dec27 (P:Scope) :
 RootPortFifth198 (U5RealRemainingHighDegreeOnAnyFifthScopeDec26 P) ↔
 RootPortFifth198 (U5HighExceptActualWidth500Through37Dec27 P) := by
 constructor
 · intro old a b c s g lo E ha au w nonhit hard
   exact old s ⟨g.1.1,g.2⟩ lo E ha au w nonhit hard
 · intro rem a b c s g lo E ha au w nonhit hard
   by_cases take : 500≤b ∧ 100*(c-L a b)≤37*b
   · exact H3Split28.lower500 ha au take.1 lo E take.2 g.1.2
   · exact rem s ⟨⟨g.1,take⟩,g.2⟩ lo E ha au w nonhit hard

#print axioms fifth_original_high_arm_iff_its_actual_remainder_after_lower500_dec27
end RectangularH3.Backwards107.YearEnd
