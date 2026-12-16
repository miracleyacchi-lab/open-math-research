import Init.Data.Nat.Bitwise.Lemmas
import Lean.Elab.Tactic.Omega
namespace RectangularH3.QuotientBinary

def digit (w W k : Nat) := (w >>> (W*k)) % (2^W)

def spread (W z : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, o => (if z.testBit o then 1 else 0) + 2^W * spread W z n (o+1)

theorem digit_xor (u v W k : Nat) : digit (u ^^^ v) W k = digit u W k ^^^ digit v W k := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [digit,Nat.shiftRight_xor_distrib,Nat.testBit_mod_two_pow,Nat.testBit_xor]
  by_cases hj : j<W <;> simp [hj]

theorem digit_spread_mul {w W z n o k : Nat} (hw : w<2^W) (hk : k<n) :
    digit (spread W z n o * w) W k = if z.testBit (o+k) then w else 0 := by
  induction n generalizing o k with
  | zero => omega
  | succ n ih =>
    let a := if z.testBit o then w else 0
    let b := spread W z n (o+1)*w
    have ha : a<2^W := by
      dsimp [a]
      split
      · exact hw
      · exact Nat.two_pow_pos _
    have hmul : spread W z (n+1) o*w = a+2^W*b := by
      simp only [spread,Nat.add_mul,Nat.mul_assoc,a,b]
      split <;> simp
    rw [hmul]
    cases k with
    | zero =>
      simp [digit,a,Nat.mod_eq_of_lt ha]
    | succ k =>
      have he : W*(k+1)=W+W*k := by rw [Nat.mul_succ,Nat.add_comm]
      have hdiv : (a+2^W*b)/2^W=b := by
        rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt ha,Nat.zero_add]
      change ((a+2^W*b) >>> (W*(k+1))) % (2^W) = _
      rw [he,Nat.shiftRight_eq_div_pow,Nat.pow_add,← Nat.div_div_eq_div_mul,hdiv]
      have h' := ih (o:=o+1) (k:=k) (by omega)
      simpa only [digit,Nat.shiftRight_eq_div_pow,b,show o+1+k=o+(k+1) by omega] using h'


#print axioms digit_spread_mul
end RectangularH3.QuotientBinary
