import OddException
import OddClosedLarge

namespace RectangularH3.Four

theorem odd_second_checked {a b c : ℕ} (h : Strict a b c) (ha : 5≤a)
    (hE : deficit a b c = L a b+2) (ho : Odd (a+b)) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨m,hm⟩ := ho
  apply odd_second_of_broad (fun _ _ _ _ H hA hB hM hN hW _ =>
    odd_shared_large_grid H hA hB hM hN hW) (m:=m) h ha hE
  omega

#print axioms odd_second_checked
end RectangularH3.Four
