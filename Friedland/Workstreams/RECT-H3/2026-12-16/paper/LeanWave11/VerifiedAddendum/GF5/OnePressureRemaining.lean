import SecondNormalOne
import GF5ShardF42566Grid

namespace RectangularH3.Four

theorem strict_second_except_last {a b c : ℕ} (h : Strict a b c)
    (hE : deficit a b c=L a b+2) (hLast : (a,b,c)≠(4,27,72)) :
    GridSpan a b c (expected a b c) := by
  by_cases h25 : (a,b,c)=(4,25,66)
  · rcases Prod.mk.inj h25 with ⟨rfl,hrest⟩
    rcases Prod.mk.inj hrest with ⟨rfl,rfl⟩
    exact Packed5.GF5ShardF42566.exact_grid
  · exact strict_second_except_two h hE h25 hLast

#print axioms strict_second_except_last
end RectangularH3.Four
