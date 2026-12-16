import PackedDigit
import PackedGF2

/-! Binary fold of right-inverse lanes. Only the low W bits are used.
A depth-d fold takes d shifts/XORs to select among 2^d coefficients. -/
namespace RectangularH3.QuotientBinary.Lanes
open Binary (accum)

theorem accum_append (f : Nat → Nat) (n m : Nat) :
    accum f (n+m) = accum f n ^^^ accum (fun j => f (n+j)) m := by
  induction m with
  | zero => simp [accum]
  | succ m ih => rw [← Nat.add_assoc,accum,ih,accum,Nat.xor_assoc]

theorem accum_xor (f g : Nat → Nat) (n : Nat) :
    accum (fun i => f i ^^^ g i) n = accum f n ^^^ accum g n := by
  induction n with
  | zero => simp [accum]
  | succ n ih =>
    simp only [accum,ih]
    rw [Nat.xor_assoc,
      ← Nat.xor_assoc (accum g n),Nat.xor_comm (accum g n) (f n),
      Nat.xor_assoc,Nat.xor_assoc]

def fan (W : Nat) : Nat → Nat → Nat
  | 0, x => x
  | d+1, x => fan W d (x ^^^ (x >>> (W*2^d)))

theorem digit_shift (x W j k : Nat) :
    digit (x >>> (W*j)) W k = digit x W (j+k) := by
  simp only [digit,Nat.mul_add,Nat.shiftRight_add]

theorem fan_digit (x W d k : Nat) :
    digit (fan W d x) W k = accum (fun j => digit x W (k+j)) (2^d) := by
  induction d generalizing x with
  | zero => simp [fan,accum]
  | succ d ih =>
    rw [fan,ih,Nat.pow_succ,Nat.mul_two,accum_append]
    simp only [digit_xor,digit_shift]
    rw [accum_xor]
    simp only [Nat.add_assoc,Nat.add_comm]

theorem digit_and (x y W j : Nat) :
    digit (x &&& y) W j = digit x W j &&& digit y W j := by
  apply Nat.eq_of_testBit_eq
  intro t
  simp only [digit,Nat.shiftRight_and_distrib,Nat.testBit_mod_two_pow,Nat.testBit_and]
  by_cases h : t<W <;> simp [h]

def select (W d A z : Nat) := digit (fan W d
  (A &&& (spread W z (2^d) 0 * (2^W-1)))) W 0

theorem select_eq (W d A z : Nat) :
    select W d A z = accum (fun j => if z.testBit j then digit A W j else 0) (2^d) := by
  rw [select,fan_digit]
  suffices hh : ∀ n, n ≤ 2^d →
      accum (fun j => digit (A &&& (spread W z (2^d) 0 * (2^W-1))) W (0+j)) n =
      accum (fun j => if z.testBit j then digit A W j else 0) n from hh _ (Nat.le_refl _)
  intro n
  induction n with
  | zero => intro; rfl
  | succ n ih =>
    intro hn
    have hW : 2^W-1 < 2^W := Nat.sub_lt (Nat.two_pow_pos W) (by decide)
    rw [accum,accum,ih (by omega),Nat.zero_add,digit_and,digit_spread_mul hW hn,Nat.zero_add]
    split
    · have hlt : digit A W n < 2^W := Nat.mod_lt _ (Nat.two_pow_pos W)
      rw [Nat.and_two_pow_sub_one_of_lt_two_pow hlt]
    · simp

#print axioms fan_digit
#print axioms select_eq
end RectangularH3.QuotientBinary.Lanes
