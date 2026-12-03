import Mathlib

/- Arithmetic candidates; not compiled in this environment. -/
namespace Erdos1052PrimitiveHalves
variable {R : Type*} [CommRing R]

theorem sign_step_three (x y : R) (hx : x^2 + 1 = 0)
    (hy : x + y + 1 = 0) : x^3 - y*x + 1 = 0 := by
  linear_combination (x+1)*hx - x*hy

theorem sign_step_five (x y : R) (hx : x^2 + 1 = 0)
    (hy : x + y + 1 = 0) : x^5 - y*x^2 + 1 = 0 := by
  linear_combination (x^3-x-y)*hx + hy

theorem sign_step_seven (x y : R) (hx : x^2 + 1 = 0)
    (hy : x + y + 1 = 0) : x^7 + y*x^3 + 1 = 0 := by
  linear_combination (x^5-x^3+y*x+x+1)*hx - x*hy

theorem no_pure_partner (p C : ℕ) (hp : p % 3 = 1)
    (hC : C % 3 = 1) (heq : p+1 = 4*C) : False := by
  omega

#print axioms sign_step_three
#print axioms sign_step_five
#print axioms sign_step_seven
#print axioms no_pure_partner
end Erdos1052PrimitiveHalves
