import OrbitPackedDot28

/-!
Carry-free packed convolution. A word w in which all 12-bit digits
are bounded by m can be multiplied by k lane-wise when k*m<4096.
The digit lemmas quantify over the unused high end as well.
-/
namespace RectangularH3.OrbitFixed28.Five.Packed
open Lanes (digit digit_succ)
open Packed5 (pack)

def Bound (x m : Nat) : Prop := ∀ j, digit x j ≤ m

variable {x y m n k : Nat}

theorem bound_zero : Bound 0 0 := by
  intro j
  simp [digit]

theorem bound_shift (h : Bound x m) : Bound (4096*x) m := by
  intro j
  cases j with
  | zero => simp [digit]
  | succ i =>
    rw [digit_succ, Nat.mul_div_cancel_left _ (by decide : 0 < 4096)]
    exact h i

theorem low (h : Bound x m) : x%4096 ≤ m := h 0

theorem tail (h : Bound x m) : Bound (x/4096) m :=
  fun j => by rw [← digit_succ]; exact h _

theorem div_of_nocarry (h : x%4096 + y%4096 < 4096) :
    (x+y)/4096 = x/4096 + y/4096 := by
  have he : x+y = x%4096+y%4096 + 4096*(x/4096+y/4096) := by omega
  rw [he, Nat.add_mul_div_left _ _ (by decide : 0<4096), Nat.div_eq_of_lt h,Nat.zero_add]

theorem digit_add (hx : Bound x m) (hy : Bound y n) (hk : m+n < 4096) (j : Nat) :
    digit (x+y) j = digit x j + digit y j := by
  have h : x%4096+y%4096 < 4096 := Nat.lt_of_le_of_lt (Nat.add_le_add (low hx) (low hy)) hk
  induction j generalizing x y with
  | zero =>
    change (x+y)%4096 = x%4096 + y%4096
    rw [Nat.add_mod, Nat.mod_eq_of_lt h]
  | succ j ih =>
    rw [digit_succ, digit_succ, digit_succ, div_of_nocarry h]
    exact ih (tail hx) (tail hy) (Nat.lt_of_le_of_lt (Nat.add_le_add (low (tail hx)) (low (tail hy))) hk)

theorem bound_add (hx : Bound x m) (hy : Bound y n) (hk : m+n < 4096) :
    Bound (x+y) (m+n) := by
  intro j
  rw [digit_add hx hy hk]
  exact Nat.add_le_add (hx j) (hy j)

theorem digit_mul (hx : Bound x m) (hk : k*m < 4096) :
    Bound (k*x) (k*m) ∧ ∀ j, digit (k*x) j = k*digit x j := by
  induction k with
  | zero =>
    simp only [Nat.zero_mul]
    exact ⟨bound_zero,fun j => Nat.eq_zero_of_le_zero (bound_zero j)⟩
  | succ k ih =>
    rw [Nat.succ_mul] at hk
    obtain ⟨hp,hq⟩ := ih (by omega)
    rw [Nat.succ_mul, Nat.succ_mul]
    refine ⟨bound_add hp hx hk, ?_⟩
    intro j
    rw [digit_add hp hx hk, hq,Nat.succ_mul]

theorem fill_formula (w n : Nat) : fill w n = pack 4096 n (fun _ => w) := by
  have h (n : Nat) : (4096^n-1) = 4095 * pack 4096 n (fun _ => 1) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pack, Nat.pow_succ]
      have hp : 0 < 4096^n := Nat.pow_pos (by decide)
      omega
  unfold fill
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_mul, show 2^12 = 4096 by rfl,
    h, Nat.mul_div_cancel_left _ (by decide : 0<4095),Nat.mul_comm,← Packed5.pack_mul]
  simp only [Nat.mul_one]

theorem bound_word (hm : m < 4096) (h : x &&& fill m n = x) : Bound x m := by
  rw [fill_formula] at h
  induction n generalizing x with
  | zero =>
    rw [pack,Nat.and_zero] at h
    rw [← h]
    exact fun j => Nat.le_trans (bound_zero j) (Nat.zero_le _)
  | succ n ih =>
    have h0 := (Lanes.unpack hm h).2 0 (Nat.succ_pos _)
    have hi := congrArg (fun z : Nat => z >>> 12) h
    change (x &&& pack 4096 (n+1) (fun _ => m)) >>> 12 = x >>> 12 at hi
    rw [Nat.shiftRight_and_distrib,Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_eq_div_pow,pack] at hi
    change x/4096 &&& ((m + 4096 * pack 4096 n (fun _ => m))/4096) = x / 4096 at hi
    rw [Nat.add_mul_div_left _ _ (by decide : 0<4096), Nat.div_eq_of_lt hm,Nat.zero_add] at hi
    intro j
    cases j with
    | zero => exact h0
    | succ j => rw [digit_succ]; exact ih hi j

theorem digit_power (k j : Nat) : digit (4096^k) j = if k = j then 1 else 0 := by
  induction j generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => simp [digit, Nat.pow_succ]
  | succ j ih =>
    rw [digit_succ]
    cases k with
    | zero =>
      change digit 0 j = _
      exact Nat.eq_zero_of_le_zero (bound_zero j)
    | succ k =>
      rw [Nat.pow_succ,Nat.mul_div_cancel _ (by decide : 0<4096),ih]
      simp

theorem ok_digit {t : Nat} (h : Lanes.ok x t (fill 511 n) = true) (j : Nat) :
    digit x j % 5 = if t = j then 1 else 0 := by
  let q := (x-4096^t)/5
  change ((x == 4096^t+5*q) && ((q &&& fill 511 n) == q)) = true at h
  rw [Bool.and_eq_true] at h
  have hp : Bound (4096^t) 1 := by intro i; rw [digit_power]; split <;> decide
  have hv := bound_word (by decide : 511<4096) (eq_of_beq h.2)
  obtain ⟨hb,hm⟩ := digit_mul (k:=5) hv (by decide)
  rw [show x = 4096^t+5*q from eq_of_beq h.1, digit_add hp hb (by decide),
    hm,digit_power,Nat.add_mul_mod_self_left]
  split <;> rfl

#print axioms digit_mul
#print axioms bound_word
#print axioms ok_digit
end RectangularH3.OrbitFixed28.Five.Packed
