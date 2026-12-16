import ShortPerfectPropagation

namespace RectangularH3.ShortPerfect
open ShortPlateau

/-- Every odd first axis, all four layers immediately below L,
and the entire indicated parity ray, not just its first width. -/
theorem odd_four_strips {a u : ℕ} (ha : 13 ≤ a) (ho : a%2=1)
    (h₁ : u+2<a) (h₂ : a≤u+6) (k : ℕ) :
    let b := (a/2)*J a u + 2*k
    GridSpan a b (b+u) (expected a b (b+u)) := by
  have hj : a ≤ J a u := by unfold J; omega
  have hw : a ≤ a/2 * J a u := by
    simpa using (Nat.mul_le_mul (show 1≤a/2 by omega) hj)
  exact uniform_tail (t:=a/2) (h:=1) (by omega) hw (by omega) h₁
    (by omega) (by rw [Nat.one_mul]) (by unfold D; omega) k

/-- Every even first axis at least 14, second layer below L.
The full ray here starts at (a/2-1)(a-3). -/
theorem even_second_strip {a : ℕ} (ha : 14≤a) (ho : a%2=0) (k : ℕ) :
    let b := (a/2-1)*(a-3) + 2*k
    GridSpan a b (b+(a-4)) (expected a b (b+(a-4))) := by
  have hw : a ≤ (a/2-1)*(a-3) := by
    have := Nat.mul_le_mul (show 2≤a/2-1 by omega) (le_refl (a-3))
    omega
  apply uniform_tail (t:=a/2-1) (h:=2) (by omega) hw (by omega) (by omega)
    (by omega) _ (by unfold D; omega) k
  rw [show J a (a-4)=2*(a-3) by unfold J; omega]
  ring

/-- Additional first layer for a=2 mod 4 or 4 mod 8, uniform in k. -/
theorem upper_first_strip {a h t : ℕ} (ha : 13≤a) (ht : a=2*(h*t)+h)
    (_hh : 1≤h) (hh' : h≤4) (k : ℕ) :
    let b := t*J a (a-3) + 2*k
    GridSpan a b (b+(a-3)) (expected a b (b+(a-3))) := by
  have ht' : 1 ≤ t := by
    by_contra! h
    rw [show t=0 by omega,Nat.mul_zero] at ht
    omega
  have hw : a ≤ t*J a (a-3) := by
    simpa using Nat.mul_le_mul ht' (show a≤J a (a-3) by unfold J; omega)
  apply uniform_tail (t:=h*t) (h:=h) (by omega) hw (by omega) (by omega)
    ht (by ring) _ k
  rw [show D a (a-3)=1 by unfold D; omega,Nat.mul_one]
  exact hh'

#print axioms odd_four_strips
#print axioms even_second_strip
#print axioms upper_first_strip
end RectangularH3.ShortPerfect
