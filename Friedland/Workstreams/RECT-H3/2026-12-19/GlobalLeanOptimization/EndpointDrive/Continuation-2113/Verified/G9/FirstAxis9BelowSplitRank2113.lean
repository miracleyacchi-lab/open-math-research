import Plateau
namespace RectangularH3
private theorem rank9Ix2113 : ∀ x : Fin 8, expected 9 (2*(x.val+5)) (2*(x.val+5)+8)=9*(x.val+5)+2 := by decide +kernel
theorem expected_9_even_short_below2113 {m : ℕ} (hm : 5≤m) (hm' : m≤12) :
    expected 9 (2*m) (2*m+8) = 9*m+2 := by
  let x : Fin 8 := ⟨m-5,by omega⟩
  have hx : x.val+5=m := by dsimp [x]; omega
  simpa only [hx] using rank9Ix2113 x
#print axioms expected_9_even_short_below2113
end RectangularH3
