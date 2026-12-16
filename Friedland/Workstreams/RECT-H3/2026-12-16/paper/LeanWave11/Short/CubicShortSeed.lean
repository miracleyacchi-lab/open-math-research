import LastShortSeed

namespace RectangularH3.ShortPlateau
open scoped Nat

/-- The limiting seed for odd first axis and gap two is genuinely
of cubic-width scale. This is a lower bound on the seed width, not
a claim that no geometric theorem can cover it. -/
theorem cubic_seed_bound {a : ℕ} (ha : 5≤a) (ho : a%2=1) :
    let e := a+1
    let k := lastTick a e 2
    let b := e+2*k
    expected a b (b+2)=limitingOffset a e 2+a*k ∧
      2*b+a≥a^2*(a-4) ∧ limitingSlope a e 2=1 := by
  intro e k b
  have hD : D a 2=a-4 := by unfold D; omega
  have hJ : J a 2=a := by unfold J; omega
  have hH : limitingNumerator a e 2=a*(a+6) := by
    unfold limitingNumerator e
    rw [hD,show 2*(a+1)-(a-4)=a+6 by omega]
  have hP : a%4=1 ∨ a%4=3 := by omega
  have hmod : limitingNumerator a e 2%4=3 := by
    rw [hH,Nat.mul_mod]
    have he : (a+6)%4=(a%4+2)%4 := by omega
    rw [he]
    rcases hP with Hp|Hp <;> rw [Hp]
  have hS : limitingSlope a e 2=1 := by unfold limitingSlope; omega
  have G := (limiting_offset_iff (e:=e) (u:=2) (by omega) (by dsimp [e]; omega) k).2
    (show lastTick a e 2≤k by rfl)
  refine ⟨G,?_,hS⟩
  have H := (firstTick_iff (show 0<limitingSlope a e 2 from limitingSlope_pos a e 2)).1
    (show firstTick (a*D a 2*J a 2) (2*e+J a 2) (limitingSlope a e 2)≤k from le_rfl)
  rw [hS,Nat.mul_one,hD,hJ] at H
  have hM : a^2*(a-4)=a*(a-4)*a := by ring
  rw [hM]
  dsimp [b]
  omega

#print axioms cubic_seed_bound
end RectangularH3.ShortPlateau
