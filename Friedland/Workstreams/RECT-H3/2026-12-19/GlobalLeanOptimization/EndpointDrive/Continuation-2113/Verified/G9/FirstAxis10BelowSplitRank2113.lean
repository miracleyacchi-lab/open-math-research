import Plateau
namespace RectangularH3
private theorem rank10Ix2113 : ∀ x : Fin 3, expected 10 (2*(x.val+5)) (2*(x.val+5)+9)=10*(x.val+5)+2 := by decide +kernel
theorem expected_10_even_short_below2113 {m : ℕ} (hm : 5≤m) (hm' : m≤7) :
    expected 10 (2*m) (2*m+9) = 10*m+2 := by
  let x : Fin 3 := ⟨m-5,by omega⟩
  have hx : x.val+5=m := by dsimp [x]; omega
  simpa only [hx] using rank10Ix2113 x
#print axioms expected_10_even_short_below2113
end RectangularH3
