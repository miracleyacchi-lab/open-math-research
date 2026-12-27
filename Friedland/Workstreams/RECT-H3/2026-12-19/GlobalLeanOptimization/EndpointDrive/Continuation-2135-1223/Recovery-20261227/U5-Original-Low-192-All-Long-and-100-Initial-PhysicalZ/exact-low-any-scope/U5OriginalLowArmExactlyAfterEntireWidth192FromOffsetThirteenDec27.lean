import U5ActualTwoOwnerAndTrueSplitGridForEveryLongLowWidth192Dec27
namespace RectangularH3.Backwards107.YearEnd
def FifthLowOutsideTheActualTrueWidth192Offset13Dec27 (P:Scope) : Scope := fun a b c =>
 U5RealRemainingFiniteLowDegreeThroughSharp51Dec26 P a b c ∧ ¬(192≤b ∧ L a b+13≤c)
theorem original_fifth_low_at_any_scope_iff_after_unconditional_long_low192_grid_dec27 (P:Scope) :
 RootPortFifth198 (U5RealRemainingFiniteLowDegreeThroughSharp51Dec26 P) ↔
 RootPortFifth198 (FifthLowOutsideTheActualTrueWidth192Offset13Dec27 P) := by
 constructor
 · intro old a b c s g lo E ha ua w nonhit hard
   exact old s ⟨g.1.1,g.2⟩ lo E ha ua w nonhit hard
 · intro rem a b c s g lo E ha ua w nonhit hard
   by_cases paid : 192≤b ∧ L a b+13≤c
   · exact V24Central.lowWideLongGridAtActual192Dec27 ha ua paid.1 paid.2 g.1.2.2.2.2 E
   · exact rem s ⟨⟨g.1,paid⟩,g.2⟩ lo E ha ua w nonhit hard
#print axioms original_fifth_low_at_any_scope_iff_after_unconditional_long_low192_grid_dec27
end RectangularH3.Backwards107.YearEnd
