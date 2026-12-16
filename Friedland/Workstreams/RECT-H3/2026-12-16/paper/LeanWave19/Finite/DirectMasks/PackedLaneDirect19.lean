import PackedLaneFold18

/-! A packed label selector can be read without a separate witness of its
transpose. One packed AND/multiplication makes an exact W-bit lane mask. -/
namespace RectangularH3.QuotientBinary.Lanes

theorem digit_low (lo hi W : Nat) (hl : lo < 2^W) :
    digit (lo+2^W*hi) W 0 = lo := by
  simp [digit,Nat.mod_eq_of_lt hl]

theorem digit_tall (lo hi W k : Nat) (hl : lo < 2^W) :
    digit (lo+2^W*hi) W (k+1) = digit hi W k := by
  have he : W*(k+1)=W+W*k := by rw [Nat.mul_succ,Nat.add_comm]
  have hdiv : (lo+2^W*hi)/2^W=hi := by
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt hl,Nat.zero_add]
  simp only [digit,he,Nat.shiftRight_eq_div_pow,Nat.pow_add,← Nat.div_div_eq_div_mul,hdiv]

theorem digit_small_mul (A w W k : Nat) (hw : w < 2^W)
    (hA : ∀ j ≤ k, digit A W j ≤ 1) :
    digit (A*w) W k = digit A W k * w := by
  induction k generalizing A with
  | zero =>
    have h := hA 0 (Nat.zero_le _)
    have hmod := Nat.mul_le_mul_right w h
    simp only [digit,Nat.mul_zero,Nat.shiftRight_zero,Nat.one_mul] at hmod ⊢
    rw [Nat.mul_mod]
    have hh : A % 2^W * w < 2^W := by simpa using Nat.lt_of_le_of_lt hmod hw
    rw [Nat.mod_eq_of_lt hw,Nat.mod_eq_of_lt hh]
  | succ k ih =>
    let lo := A % 2^W
    let hi := A / 2^W
    have hlo : lo < 2^W := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hlo' : lo ≤ 1 := by simpa [lo,digit] using hA 0 (Nat.zero_le (k+1))
    have hw' : lo*w < 2^W := by
      have hh : lo*w ≤ w := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right w hlo'
      exact Nat.lt_of_le_of_lt hh hw
    have eA : lo+2^W*hi=A := Nat.mod_add_div A (2^W)
    have eB : lo*w+2^W*(hi*w)=A*w := by rw [← Nat.mul_assoc,← Nat.add_mul,eA]
    rw [← eB,digit_tall _ _ _ _ hw',← eA,digit_tall _ _ _ _ hlo]
    apply ih
    intro j hj
    rw [← digit_tall lo hi W j hlo,eA]
    exact hA _ (Nat.succ_le_succ hj)

def directMask (W n C t : Nat) :=
  ((C >>> t) &&& spread W (2^n-1) n 0) * (2^W-1)

theorem digit_test (C W k t : Nat) (ht : t < W) :
    (digit C W k).testBit t = C.testBit (W*k+t) := by
  simp [digit, ht]

theorem digit_shiftn_and_one (C W k t : Nat) (ht : t < W) :
    (digit (C >>> t) W k) &&& 1 = if (digit C W k).testBit t then 1 else 0 := by
  apply Nat.eq_of_testBit_eq
  intro m
  have h1 : (1:Nat).testBit m = decide (m=0) := by cases m <;> simp [Nat.testBit_succ]
  simp only [Nat.testBit_and,h1]
  cases m with
  | zero =>
    have hw : 0 < W := by omega
    simp [digit,ht,hw,Nat.add_comm t (W*k)]
    split <;> simp_all
  | succ m => split <;> simp [Nat.testBit_succ]

theorem small_digit (W n C t k : Nat) (ht : t < W) (hk : k<n) :
    digit ((C >>> t) &&& spread W (2^n-1) n 0) W k =
      if (digit C W k).testBit t then 1 else 0 := by
  have h1 : 1 < 2^W := Nat.one_lt_two_pow (by omega)
  have hone : (2^n-1).testBit k = true := by
    simp [hk]
  rw [digit_and,← Nat.mul_one (spread W (2^n-1) n 0),digit_spread_mul h1 hk,Nat.zero_add,hone]
  simp only [↓reduceIte]
  exact digit_shiftn_and_one C W k t ht

theorem directMask_digit (W n C t k : Nat) (ht : t<W) (hk : k<n) :
    digit (directMask W n C t) W k =
      if (digit C W k).testBit t then 2^W-1 else 0 := by
  unfold directMask
  rw [digit_small_mul _ _ _ _ (Nat.sub_lt (Nat.two_pow_pos W) (by decide)),
      small_digit W n C t k ht hk]
  · split <;> simp
  · intro j hj
    rw [small_digit W n C t j ht (Nat.lt_of_le_of_lt hj hk)]
    split <;> simp

#print axioms digit_small_mul
#print axioms directMask_digit
end RectangularH3.QuotientBinary.Lanes
