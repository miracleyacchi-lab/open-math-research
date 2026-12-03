import Mathlib

namespace ConsecutiveDefect

theorem convex_upper (x y z U : ℕ)
    (h : 2*y ≤ x+z) (hz : z ≤ U) :
    2*y ≤ x+U := by omega

theorem example_zero (x y z : ℕ)
    (hx : 35 ∣ x) (hy : 34 ∣ y)
    (h1 : x ≤ 48) (h2 : y ≤ 68) (h3 : z ≤ 100)
    (hm : x ≤ y) (hc : 2*y ≤ x+z) : x = 0 := by
  obtain ⟨u, hu⟩ := hx
  obtain ⟨v, hv⟩ := hy
  omega

end ConsecutiveDefect
