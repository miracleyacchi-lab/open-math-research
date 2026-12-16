import OrbitZipDigits29

/-! The selected center of block e is the lane re+(r-1).  We only need
that the mask is one on these lanes; no assertion about discarded
digits enters the soundness implication. -/
namespace RectangularH3.OrbitFixed28.Five.Packed
open Lanes (digit)
open Packed5 (pack)

private theorem series {p : Nat} (hp : 1<p) (n : Nat) :
    (p-1)*pack p n (fun _ => 1) + 1 = p^n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,Nat.mul_add,Nat.mul_one, Nat.mul_left_comm (p-1) p, Nat.add_comm (p-1),
      Nat.add_assoc, Nat.sub_add_cancel (by omega : 1 ≤ p), Nat.pow_succ,
      Nat.mul_comm (p^n) p,← ih,Nat.mul_add,Nat.mul_one]

theorem center_formula {r : Nat} (hr : 0 < r) (n : Nat) :
    centers r n = pack (4096^r) n (fun _ => 4095 * 4096^(r-1)) := by
  have hp : 1 < 4096^r := Nat.one_lt_pow (by omega) (by decide)
  have he : ((4096^r)^n-1) = (4096^r-1)*pack (4096^r) n (fun _ => 1) := by
    have h := series hp n
    omega
  unfold centers
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul,
    Nat.one_mul,Nat.pow_mul, Nat.pow_mul, Nat.pow_mul, show 2^12 = 4096 by rfl,
    he,Nat.mul_div_cancel_left _ (by omega),Nat.mul_comm,← Packed5.pack_mul]
  simp only [Nat.mul_one]

theorem digit_div (x j : Nat) : digit x j = (x/4096^j)%4096 := by
  unfold digit
  rw [Nat.shiftRight_eq_div_pow, Nat.pow_mul]

theorem digit_offset (x i j : Nat) : digit x (i+j) = digit (x/4096^i) j := by
  rw [digit_div, digit_div, Nat.div_div_eq_div_mul, Nat.pow_add]

theorem center_digit {n e r : Nat} (hr : 0<r) (he : e<n) :
    digit (centers r n) (r*e+(r-1)) = 4095 := by
  rw [center_formula hr]
  have hr' : 4096^r = 4096^(r-1)*4096 := by
    rw [← Nat.pow_succ,show (r-1).succ=r by omega]
  have hb : 4095*4096^(r-1) < 4096^r := by
    rw [hr',Nat.mul_comm]
    exact Nat.mul_lt_mul_of_pos_left (by decide) (Nat.pow_pos (by decide))
  induction n generalizing e with
  | zero => omega
  | succ n ih =>
    cases e with
    | zero =>
      rw [Nat.mul_zero,Nat.zero_add,digit_div,pack,hr',Nat.mul_comm 4095, Nat.mul_assoc,
        ← Nat.mul_add,Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide)),
        Nat.add_mul_mod_self_left]
    | succ e =>
      rw [Nat.mul_succ, Nat.add_comm (r*e), Nat.add_assoc,digit_offset,pack,
        Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),Nat.div_eq_of_lt hb,Nat.zero_add]
      exact ih (Nat.lt_of_succ_lt_succ he)

theorem mask_digit {x m j : Nat} (hm : digit m j = 4095) :
    digit (x &&& m) j = digit x j := by
  change ((x &&& m) >>> (12*j)) % 2^12 = (x >>> (12*j)) % 2^12
  change (m >>> (12*j)) % 2^12 = 2^12-1 at hm
  rw [Nat.shiftRight_and_distrib,Nat.and_mod_two_pow,hm,Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_mod]

theorem center_ok {x r n t : Nat} (hr : 0<r)
    (ho : Lanes.ok (x &&& centers r n) (r*t+(r-1)) (fill 511 (r*n)) = true)
    (e : Nat) (he : e<n) :
    digit x (r*e+(r-1)) % 5 = if t=e then 1 else 0 := by
  have hh := ok_digit ho (r*e+(r-1))
  rw [mask_digit (center_digit hr he)] at hh
  have heq : r*t=r*e ↔ t=e := ⟨Nat.eq_of_mul_eq_mul_left hr, congrArg (r*·)⟩
  simpa only [Nat.add_right_cancel_iff,heq] using hh

#print axioms center_ok
end RectangularH3.OrbitFixed28.Five.Packed
