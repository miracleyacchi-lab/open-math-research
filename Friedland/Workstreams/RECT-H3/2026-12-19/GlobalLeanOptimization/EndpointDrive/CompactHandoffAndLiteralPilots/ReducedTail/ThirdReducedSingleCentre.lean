import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

namespace RectangularH3.LowDeficit.ThirdReducedTail

/-- Numerator bound for the single-centre reduction. The input on the critical
remainder is subtraction-free. Substituting R=T*g and c=v*g is exact; the
subsequent incidence and receiver geometry are not claimed by this lemma. -/
theorem singleCentre_numerator_bound
    {a b E L T v g : ℕ}
    (ha : 13 ≤ a) (hL : L = a+b-2) (hE : E ≤ 3*b) (hv : v ≤ 4)
    (hlong : L < v*g)
    (hcrit : (T*g)*L < (v*g)*E + L + v*g) :
    T ≤ 12 := by
  have hprod : g*(T*L) < g*(v*(E+2)) := calc
    g*(T*L) = (T*g)*L := by ring
    _ < (v*g)*E+L+v*g := hcrit
    _ < (v*g)*E+(v*g)+v*g := Nat.add_lt_add_right (Nat.add_lt_add_left hlong _) _
    _ = g*(v*(E+2)) := by ring
  have hu : T*L < v*(E+2) := by
    by_contra! h
    exact (Nat.not_le_of_gt hprod) (Nat.mul_le_mul_left g h)
  have hupper : v*(E+2) ≤ 12*b+8 := calc
    v*(E+2) ≤ 4*(3*b+2) := Nat.mul_le_mul hv (by omega)
    _ = 12*b+8 := by omega
  by_contra! hn
  have hmul := Nat.mul_le_mul_right L (show 13 ≤ T by omega)
  omega

#print axioms singleCentre_numerator_bound
end RectangularH3.LowDeficit.ThirdReducedTail
