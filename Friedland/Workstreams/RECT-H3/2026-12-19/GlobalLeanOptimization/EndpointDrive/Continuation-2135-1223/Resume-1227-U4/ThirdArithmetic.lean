import Target
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Nat.Sqrt
open RectangularH3
namespace RectangularH3.V24Third

set_option maxHeartbeats 2500000

def threshold (x : ℕ) := max (max 4 ((x+2)/3)) (16*Nat.sqrt x)

theorem activeCost {a b j q : ℕ} (ha : 25≤a) (hj : 3≤j) (ja : 3*j≤a+2)
    (hw : threshold (a^2) ≤ b) (l : j≤q) (u : q≤j+1) :
    let k := j+2
    let d := j+1
    let v := a-2*j-2
    1 ≤ q ∧ 1 ≤ k-1 ∧ v≤a-k ∧ 1+v≤a-d ∧ 1+v+1+(k-q)*(d-1)≤a ∧
    (k-1)^2≤b-1 ∧ (k-1)*d*(a-k)≤(b-1)*v := by
  intro k d v
  have h : a^2≤3*b := by unfold threshold at hw;omega
  have w : 16*a≤b := by
    have t : 16*Nat.sqrt (a^2)≤b := le_trans (le_max_right _ _) hw
    rwa [Nat.pow_two,Nat.sqrt_eq] at t
  have e : (j+1)*(j+1)≤b-1 := by
    have i : 5*(j+1)≤2*a := by omega
    have z := Nat.mul_le_mul i i
    nlinarith [show b≤b-1+1 by omega]
  have p : (j+1)*(j+1)*(a-k)≤(b-1)*v := by
    have prod (x y : ℕ) (xp : 0<x) (one : x*(a-k)≤y*v)
        (two : y*((j+1)*(j+1))≤x*(b-1)) : (j+1)*(j+1)*(a-k)≤(b-1)*v := by
      apply Nat.le_of_mul_le_mul_left _ xp
      nlinarith only [Nat.mul_le_mul_left ((j+1)*(j+1)) one,Nat.mul_le_mul_right v two]
    have z := Nat.mul_le_mul (show 3*(j+1)≤a+5 by omega) (show 3*(j+1)≤a+5 by omega)
    by_cases big : 46≤a
    · apply prod 3 7 (by decide) (by unfold k v;omega)
      nlinarith [show b≤b-1+1 by omega]
    by_cases mid : 34≤a
    · apply prod 2 5 (by decide) (by unfold k v;omega)
      nlinarith [show b≤b-1+1 by omega,show a*a≤45*a from Nat.mul_le_mul_right _ (by omega)]
    · apply prod 1 3 (by decide) (by unfold k v;omega)
      nlinarith [show b≤b-1+1 by omega,show a*a≤33*a from Nat.mul_le_mul_right _ (by omega)]
  have g := Nat.mul_le_mul_right (d-1) (show k-q≤2 by unfold k;omega)
  rw [show k-1=j+1 by unfold k;omega,Nat.pow_two]
  unfold d k v at *
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,p⟩

theorem labels {a b : ℕ} (Q : ℚ) (ha : 25≤a) (hw : threshold (a^2)≤b)
    (lo : 3*(b:ℚ)<Q*(a+(b:ℚ)-2)) (up : Q*(3*(a+(b:ℚ)-2)-5)≤a*(b:ℚ)) :
    let LL := (a:ℚ)+b-2
    let j := ⌈Q+5/(LL-5)⌉₊
    let d := ⌈(Q*LL+j+2)/b⌉₊
    3≤j ∧ 3*j≤a+2 ∧ (d=j ∨ d=j+1) := by
  intro LL j d
  have h : a^2≤3*b := by unfold threshold at hw;omega
  have h1 : (25:ℚ)≤a := by exact_mod_cast ha
  have h2 : (a:ℚ)^2≤3*b := by exact_mod_cast h
  have h3 : 25*(a:ℚ)≤3*b := by nlinarith
  have lp : 0<LL-5 := by unfold LL;linarith
  have bp : 0<(b:ℚ) := by linarith
  have ql : 2<Q := by
    by_contra! g
    nlinarith [mul_le_mul_of_nonneg_right g (show 0≤(a:ℚ)+b-2 by linarith)]
  have qu : 3*(Q+5/(LL-5))≤a := by
    have lim : 3*Q≤a := by
      apply le_of_mul_le_mul_right _ bp
      nlinarith
    have hs : 15≤((a:ℚ)-3*Q)*(LL-5) := by
      unfold LL;nlinarith [mul_nonneg (show 0≤(a:ℚ)-3*Q by linarith) (show 0≤(a:ℚ)-7 by linarith)]
    have := (div_le_iff₀ lp).mpr hs
    rw [show (15:ℚ)=3*5 by norm_num,mul_div_assoc] at this
    linarith
  have ji : Q+5/(LL-5) ≤ (j:ℚ) := Nat.le_ceil _
  have jj : (j:ℚ) < Q+5/(LL-5)+1 :=
    Nat.ceil_lt_add_one (by have := div_nonneg (by norm_num : 0≤(5:ℚ)) lp.le;linarith)
  have jq : Q≤(j:ℚ) := by have := div_nonneg (by norm_num : 0≤(5:ℚ)) lp.le;linarith
  have jl : 2<j := by exact_mod_cast (show (2:ℚ)<j by linarith)
  have ju : 3*j<a+3 := by exact_mod_cast (show 3*(j:ℚ)<a+3 by linarith)
  have du : d≤j+1 := by
    apply Nat.ceil_le.mpr
    rw [div_le_iff₀ bp]
    push_cast
    have := mul_le_mul_of_nonneg_right jq (show 0≤LL by linarith)
    have z := mul_le_mul_of_nonneg_right (show 3*(j:ℚ)<a+3 by linarith).le (show 0≤(a:ℚ)-1 by linarith)
    unfold LL at *
    nlinarith
  have dl : j-1<d := by
    apply Nat.lt_ceil.mpr
    rw [lt_div_iff₀ bp,Nat.cast_sub (by omega)]
    push_cast
    have z : 5/(LL-5)*(b:ℚ)≤5 := by
      apply le_trans (mul_le_mul_of_nonneg_left (show (b:ℚ)≤LL-5 by unfold LL;linarith)
        (show 0≤5/(LL-5) by positivity))
      rw [div_mul_cancel₀ _ lp.ne']
    have jx := mul_lt_mul_of_pos_right jj bp
    have extra : 5 ≤ Q*(LL-b) := by unfold LL;nlinarith
    linarith
  omega

end RectangularH3.V24Third
