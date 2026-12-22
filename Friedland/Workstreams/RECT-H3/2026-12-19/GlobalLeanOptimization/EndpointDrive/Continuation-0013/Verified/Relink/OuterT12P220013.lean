import OddSevenT4AfterOddT2ResidualCut2333
import OuterT12Numbers0013
import OuterT23P220013
namespace RectangularH3.Backwards107
theorem outer_t12_p22_0013 {a b c : Nat} (ha:25≤a)(ha':a≤47)(hb:400*a≤b)
    (hcase:c=L a b+1 ∨ (c=L a b+2 ∧ b%2=0)) : ¬scopeAfterOddSevenT42333 a b c := by
  intro hp
  have hP : scopeAfterOddFourShortShift2159 a b c := hp.1.1.1.1.1.1
  rcases outer_t12_numbers0013 ha ha' hb hcase with h|h|h|h
  · exact hP.1.1.1.1.1.1.1.1.1.2.2 h
  · exact hP.2.2 h
  · exact hP.1.2.2 h
  · exact hP.1.1.1.1.1.1.1.1.2.2 h

theorem outer_through_three_p22_0013 {a b c : Nat} (hs:Strict a b c)(ha:25≤a)(ha':a≤47)(hb:400*a≤b)
    (h1:L a b<c)(h3:c≤L a b+3) : ¬scopeAfterOddSevenT42333 a b c := by
  by_cases ht1:c=L a b+1
  · exact outer_t12_p22_0013 ha ha' hb (.inl ht1)
  by_cases ht2:c=L a b+2
  · by_cases hp:b%2=0
    · exact outer_t12_p22_0013 ha ha' hb (.inr ⟨ht2,hp⟩)
    · exact outer_t23_p22_0013 hs ha ha' hb (.inl ⟨ht2,by omega⟩)
  · exact outer_t23_p22_0013 hs ha ha' hb (.inr (by omega))
#print axioms outer_t12_p22_0013
#print axioms outer_through_three_p22_0013
end RectangularH3.Backwards107
