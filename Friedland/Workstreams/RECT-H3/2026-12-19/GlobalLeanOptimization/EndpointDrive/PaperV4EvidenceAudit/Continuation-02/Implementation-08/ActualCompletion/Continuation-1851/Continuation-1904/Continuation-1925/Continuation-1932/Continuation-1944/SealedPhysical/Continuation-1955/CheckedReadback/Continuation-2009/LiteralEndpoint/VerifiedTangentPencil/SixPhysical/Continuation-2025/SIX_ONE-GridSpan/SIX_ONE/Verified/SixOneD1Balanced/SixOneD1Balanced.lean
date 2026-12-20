import Mathlib.Algebra.Order.Floor.Div
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Fin.Embedding

namespace RectangularH3.FirstAxes.SixOne
open scoped Nat

/-- For each odd recipient with the actual paper bounds, every balanced
class admits q distinct exterior labels and 2q middle axes. -/
theorem odd_d1_balanced_bounds
    {k p ell K q : ℕ} (hk : 9 ≤ k) (hp : 2 ≤ p)
    (hpK : p ≤ 2*k+2) (hK : k ≤ K) (hell : 6 ≤ ell)
    (hq : q ≤ p ⌈/⌉ ell) :
    2*q ≤ K ∧ q ≤ p-q := by
  have he : 0 < ell := by omega
  have hpb : p ≤ ell * (K/2) := by
    calc
      p ≤ 2*k+2 := hpK
      _ ≤ 6*(k/2) := by omega
      _ ≤ ell*(K/2) := Nat.mul_le_mul hell (by omega)
  have hp₂ : p ≤ ell*(p/2) := by
    calc
      p ≤ 6*(p/2) := by omega
      _ ≤ ell*(p/2) := Nat.mul_le_mul_right _ hell
  have hkq := hq.trans ((ceilDiv_le_iff_le_mul he).mpr hpb)
  have hpq := hq.trans ((ceilDiv_le_iff_le_mul he).mpr hp₂)
  omega

/-- A balanced group cut can take q distinct exterior labels from a pool
of size p-q, with no coordinate recycling within that group. -/
def odd_d1_exterior_and_axes {k p ell K q : ℕ}
    (hk : 9 ≤ k) (hp : 2 ≤ p) (hpK : p ≤ 2*k+2)
    (hK : k ≤ K) (hell : 6 ≤ ell) (hq : q ≤ p ⌈/⌉ ell) :
    (Fin q ↪ Fin (p-q)) × (Fin (q+q) ↪ Fin K) := by
  obtain ⟨hKa,hExt⟩ := odd_d1_balanced_bounds hk hp hpK hK hell hq
  exact ⟨Fin.castLEEmb hExt, Fin.castLEEmb (by omega)⟩

#print axioms odd_d1_balanced_bounds
#print axioms odd_d1_exterior_and_axes
end RectangularH3.FirstAxes.SixOne
