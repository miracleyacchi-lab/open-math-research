import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Tactic.Linarith

/-!
# The two cases of the uniform lower band meet without a finite table

The error in the uniform ceiling is less than one rank, not less than
one whole row of a labels. Keep that gain when comparing 3m to 2b.
-/
namespace RectangularH3.Packet.Star
open scoped Nat

variable {a b c m L : ℕ}

theorem uniform_round (ha : 4≤a) (hab : a≤b) (hbc : b<c)
    (hl : L=a+b-2) (hr : a*b*c ⌈/⌉ (a+b+c-2) = a*m) :
    a*b*c ≤ (L+c)*(a*m) ∧ (L+c)*(a*m) < a*b*c + (L+c) := by
  rw [show a+b+c-2 = L+c by omega] at hr
  have hp : 0 < a*b*c := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hd : 0 < L+c := by omega
  have h : ∀ d : ℕ, a*m ≤ d ↔ a*b*c ≤ (L+c)*d := fun d =>
    hr ▸ ceilDiv_le_iff_le_mul hd
  have hlo := (h _).mp le_rfl
  refine ⟨hlo,?_⟩
  have hz : 0<a*m := Nat.pos_of_ne_zero (fun he => by rw [he,Nat.mul_zero] at hlo; omega)
  have hs : (L+c)*(a*m-1) < a*b*c := lt_of_not_ge (fun hh => by
    have := (h _).mpr hh
    omega)
  have hh := Nat.add_lt_add_right hs (L+c)
  rwa [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hz] at hh

theorem uniform_sizes (ha : 4≤a) (hab : a≤b) (hbc : b<c)
    (hl : L=a+b-2) (hr : a*b*c ⌈/⌉ (a+b+c-2) = a*m)
    (hlo : L≤c) (hhi : c+3≤2*L) : b≤m+m ∧ m+m<c ∧ m+m+m < b+b := by
  obtain ⟨h₁,h₂⟩ := uniform_round ha hab hbc hl hr
  have hac : 0<a*c := Nat.mul_pos (by omega) (by omega)
  have hw : b≤m+m := by
    have he := Nat.mul_le_mul_right (a*m) (show L+c≤c+c by omega)
    apply Nat.le_of_mul_le_mul_left _ hac
    linarith only [he,h₁]
  have hn : m+m<c := by
    by_contra! h
    have h₃ := Nat.mul_le_mul_right a (Nat.mul_le_mul_right (L+c) h)
    have h₄ := Nat.mul_le_mul_right (a*c) (show b+b+3 ≤ L+c by omega)
    have h₅ := Nat.mul_le_mul_right c ha
    have h₆ : L+c≤3*c := by omega
    linarith only [h₂,h₃,h₄,h₅,h₆,hbc]
  have hu : m+m+m < b+b := by
    by_contra! h
    have h₃ := Nat.mul_le_mul_right a (Nat.mul_le_mul_right (L+c) h)
    have h₄ := Nat.mul_le_mul_right (a*b) hhi
    have h₅ : 3*a+3*b ≤ a*b+9 := by
      have hm := Nat.mul_le_mul_left (b-3) (show 3 ≤ a by omega)
      have he : 3+(b-3)=b := by omega
      have hx := congrArg (fun v => a*v) he
      rw [Nat.mul_add] at hx
      rw [Nat.mul_comm (b-3) a] at hm
      omega
    linarith only [h₂,h₃,h₄,h₅,hhi,show L+2=a+b by omega]
  exact ⟨hw,hn,hu⟩

#print axioms uniform_sizes
end RectangularH3.Packet.Star
