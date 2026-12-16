import CriticalLiftG59
import MatchingCovers

namespace RectangularH3.ShortPerfect
open ShortPlateau Boundary.Matching
open scoped Nat

theorem lift_plateau {a b u : ℕ}
    (ha : 4 ≤ a) (hb : a ≤ b) (hu : 0 < u) (hg : u+2 < a)
    (hseed : GridSpan a b (b+u) (expected a b (b+u))) (k : ℕ)
    (hk : expected a (b+2*k) (b+2*k+u) = expected a b (b+u) + a*k) :
    GridSpan a (b+2*k) (b+2*k+u) (expected a (b+2*k) (b+2*k+u)) := by
  induction k with
  | zero => simpa using hseed
  | succ k ih =>
    have hs := step_le a (b+2*k) u hg
    have he : b + 2*(k+1) = b + 2*k + 2 := by omega
    rw [he, Nat.mul_add a k 1, Nat.mul_one] at hk
    have h₀ := rank_step_iter (e:=b) hg k
    have hi : expected a (b+2*k) (b+2*k+u) = expected a b (b+u)+a*k := by omega
    have g := G59.short_width_two ha (show a ≤ b+2*k by omega) (by omega)
      (by omega) (G59.complex_of_grid (ih hi))
    rw [he,hk,← Nat.add_assoc,← hi,show b+2*k+2+u=b+2*k+u+2 by omega]
    exact grid_of_complex g

theorem uniform_tail {a b u t h : ℕ} (ha : 4 ≤ a) (hb : a ≤ b) (hu : 0 < u)
    (hg : u+2 < a) (ht : a=2*t+h) (h0 : h*b=t*J a u) (hs : h*D a u ≤ 4)
    (k : ℕ) :
    GridSpan a (b+2*k) (b+2*k+u) (expected a (b+2*k) (b+2*k+u)) := by
  have hD : D a u + 2*u = J a u := by unfold D J; omega
  have hL : L a b + (b+u) = 2*b + J a u := by unfold L J; omega
  have hP : a*b = t*(2*b+J a u) := by
    calc
      a*b = 2*t*b + h*b := by nth_rw 1 [ht]; ring
      _ = _ := by rw [h0]; ring
  have h1 : a+b+(b+u)-2 = 2*b+J a u := by unfold J; omega
  have hR : expected a b (b+u) = (b+u)*t := by
    apply le_antisymm
    · apply (ceilDiv_le_iff_le_mul (by omega : 0<a+b+(b+u)-2)).2
      rw [hP,h1]
      exact le_of_eq (by ring)
    · have hh : a*b*(b+u) ≤ (a+b+(b+u)-2)*expected a b (b+u) :=
        (ceilDiv_le_iff_le_mul (by omega : 0<a+b+(b+u)-2)).1 (le_refl _)
      rw [hP,h1,show t*(2*b+J a u)*(b+u)=(2*b+J a u)*((b+u)*t) by ring] at hh
      exact Nat.le_of_mul_le_mul_left hh (by omega)
  have hg0 : GridSpan a b (b+u) (expected a b (b+u)) := by
    rw [hR]
    apply grid_of_matching_budget (t:=t) (by omega) (by omega) (by omega) (by omega) le_rfl
    rw [hP,←hL]
    exact le_of_eq (by ring)
  apply lift_plateau ha hb hu hg hg0 k
  apply le_antisymm (rank_step_iter hg k)
  have hS : slope a b u (expected a b (b+u)) = (h:ℤ)*D a u := by
    rw [hR]
    have h0' : (h:ℤ)*b = (t:ℤ)*J a u := by exact_mod_cast h0
    have hj : (J a u : ℤ) = (D a u : ℤ)+2*u := by omega
    rw [hj] at h0'
    have ha' : (a:ℤ) = 2*t+h := by omega
    unfold slope
    push_cast
    rw [ha']
    linear_combination -2 * h0'
  have hsk := offset_shift a u b (expected a b (b+u)) k
  rw [hS] at hsk
  have h4 : (h:ℤ)*D a u ≤ 4 := by exact_mod_cast hs
  have hx := (expected_le_iff a (b+2*k) u (expected a (b+2*k) (b+2*k+u)) hg).mp le_rfl
  have hp := pos_of_mul_pos_right (lt_of_lt_of_le (weight_pos hg) hx) (width_pos hg).le
  unfold slope at hsk hp
  omega

#print axioms lift_plateau
#print axioms uniform_tail
end RectangularH3.ShortPerfect
