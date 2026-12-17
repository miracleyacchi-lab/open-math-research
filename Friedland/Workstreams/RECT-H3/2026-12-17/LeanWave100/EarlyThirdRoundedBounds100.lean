import EarlyGlobalWeightedSlots96
import Mathlib.Tactic.Ring

/-! THIRD_GAP §3 explicit rounded class bounds. The two relative rounding
losses are used in integral cross-multiplied form; no floors are approximated
inside the proof. -/
namespace RectangularH3.EarlyTransport46

theorem rounded_class_one_lower100 {a m N T Z Q : ℕ}
    (ha : 0 < a) (hm : 348 ≤ m)
    (hN : a*m ≤ 2*N) (hT : 2*T ≤ 3*a*(m+2)) (hZ : m ≤ 4*Z)
    (hround : N*Z ≤ (Q+2)*T) : 7 ≤ Q := by
  by_contra! h
  have hq : N*Z ≤ 8*T := hround.trans (Nat.mul_le_mul_right T (by omega))
  have htop : (2*a)*(m*m) ≤ (2*a)*(96*(m+2)) := calc
    _ = 2*((a*m)*m) := by ring
    _ ≤ 2*((2*N)*(4*Z)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hN hZ)
    _ = 16*(N*Z) := by ring
    _ ≤ 16*(8*T) := Nat.mul_le_mul_left _ hq
    _ = 64*(2*T) := by ring
    _ ≤ 64*(3*a*(m+2)) := Nat.mul_le_mul_left _ hT
    _ = _ := by ring
  have hb := Nat.le_of_mul_le_mul_left htop (show 0 < 2*a by omega)
  have hlo := Nat.mul_le_mul_right m hm
  omega

theorem rounded_class_two_lower100 {a m N T Z Q : ℕ}
    (ha : 0 < a) (hm : 348 ≤ m)
    (hN : 2*a*m ≤ 7*N) (hT : 2*T ≤ 3*a*(m+2)) (hZ : m ≤ 4*Z)
    (hround : N*Z ≤ (Q+1)*T) : 11 ≤ Q := by
  by_contra! h
  have hq : N*Z ≤ 11*T := hround.trans (Nat.mul_le_mul_right T (by omega))
  have htop : (4*a)*(m*m) ≤ (4*a)*(231*(m+2)) := calc
    _ = 2*((2*a*m)*m) := by ring
    _ ≤ 2*((7*N)*(4*Z)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hN hZ)
    _ = 56*(N*Z) := by ring
    _ ≤ 56*(11*T) := Nat.mul_le_mul_left _ hq
    _ = 308*(2*T) := by ring
    _ ≤ 308*(3*a*(m+2)) := Nat.mul_le_mul_left _ hT
    _ = _ := by ring
  have hb := Nat.le_of_mul_le_mul_left htop (show 0 < 4*a by omega)
  have hlo := Nat.mul_le_mul_right m hm
  omega

theorem rounded_class_upper100 {m Z Q₁ Q₂ : ℕ}
    (hZ : 2*Z ≤ 5*m) (hweight : Q₁+2*Q₂=Z) :
    Q₁ ≤ (5*m)/2 ∧ Q₂ ≤ (5*m)/2 := by omega

theorem round_one_positive100 {a m N T Z : ℕ}
    (ha : 0 < a) (hm : 348 ≤ m)
    (hN : a*m ≤ 2*N) (hT : 2*T ≤ 3*a*(m+2)) (hZ : m ≤ 4*Z) :
    2*T ≤ N*Z := by
  by_contra! h
  have hb : 7 ≤ (0 : ℕ) := rounded_class_one_lower100 ha hm hN hT hZ (by omega)
  omega

#print axioms round_one_positive100
#print axioms rounded_class_one_lower100
#print axioms rounded_class_two_lower100
#print axioms rounded_class_upper100
end RectangularH3.EarlyTransport46
