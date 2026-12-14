import Engine
namespace Friedland.Word

theorem dlow (n i : ℕ) (hi : i<n) : digit (low n) i=8191 :=
  digit_pack n (fun _ => 8191) (by intro;decide) ⟨i,hi⟩
theorem dsmall (n i : ℕ) (hi : i<n) : digit (small n) i=3 :=
  digit_pack n (fun _ => 3) (by intro;decide) ⟨i,hi⟩
theorem dfull (n i : ℕ) (hi : i<n) : digit (full n) i=B-1 :=
  digit_pack n (fun _ => B-1) (by intro;decide) ⟨i,hi⟩

theorem part (n x i : ℕ) (hi : i<n) :
    digit (x &&& low n) i = digit x i % 8192 := by
  rw [digit_and,dlow n i hi]
  exact Nat.and_two_pow_sub_one_eq_mod _ 13

theorem first (n x i : ℕ) (hi : i<n) :
    digit ((x &&& low n)+((x >>> 13) &&& low n)) i =
    digit x i % 8192 + digit x i / 8192 % 8192 := by
  rw [digit_add _ _ n _ i hi,part _ _ _ hi,part _ _ _ hi,digit_shift _ _ _ (by decide)]
  · rfl
  · intro k hk
    rw [part _ _ _ hk,part _ _ _ hk]
    change _ < 549755813888
    omega

theorem parts (n x i : ℕ) (hi : i<n) :
    digit (fold n x) i =
    digit x i % 8192 + digit x i / 8192 % 8192 + digit x i / 67108864 % 8192 := by
  unfold fold
  rw [digit_add _ _ n _ i hi,first _ _ _ hi,part _ _ _ hi,digit_shift _ _ _ (by decide)]
  · rfl
  · intro k hk
    rw [first _ _ _ hk,part _ _ _ hk]
    change _ < 549755813888
    omega

theorem fold_lt (n x i : ℕ) (hi : i<n) : digit (fold n x) i<24576 := by
  rw [parts n x i hi]
  omega

theorem fold_mod (n x i : ℕ) (hi : i<n) :
    digit (fold n x) i % 8191=digit x i % 8191 := by
  have lt : digit x i < 549755813888 := digit_lt x i
  rw [parts n x i hi]
  generalize digit x i = d at *
  have e : d = (d % 8192 + d / 8192 % 8192 + d / 67108864 % 8192) +
      8191*(d/8192+d/67108864) := by
    have eq : d/8192/8192=d/67108864 := Nat.div_div_eq_div_mul _ _ _
    have eq2 : d/67108864/8192=0 := by
      rw [Nat.div_div_eq_div_mul]
      exact Nat.div_eq_of_lt lt
    omega
  exact (congrArg (· % 8191) e |>.trans (Nat.add_mul_mod_self_left _ _ _)).symm

theorem zeros_sound {n x : ℕ} (hz : zeros n x = true) (i : ℕ) (hi : i<n) :
    digit x i % 8191 = 0 := by
  let q := ((x+small n) >>> 13) &&& small n
  have bd (j : ℕ) (hj : j<n) : 8191 * digit q j < B := by
    unfold q
    rw [digit_and,dsmall n j hj]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ Nat.and_le_right) (by decide)
  have h : x = 8191*q := eq_of_beq hz
  rw [h,digit_mul 8191 q n bd i hi,Nat.mul_mod_right]

theorem digit_mark (j k : ℕ) (hk : k≠j) : digit (mark j) k=0 := by
  apply Nat.eq_of_testBit_eq
  intro l
  simp only [digit,mark,B,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,
    Nat.testBit_shiftLeft]
  by_cases hl : l<39
  · by_cases h : 39*k+l≥39*j
    · have le : 39≤39*k+l-39*j := by omega
      have hi : 2^39-1 < 2^(39*k+l-39*j) :=
        lt_of_lt_of_le (by decide : 2^39-1 < 2^39) (Nat.pow_le_pow_right (by decide) le)
      have a := Nat.testBit_mod_two_pow (2^39-1) (39*k+l-39*j) (39*k+l-39*j)
      rw [Nat.mod_eq_of_lt hi] at a
      simp only [lt_self_iff_false,decide_false,Bool.false_and] at a
      rw [a]
      simp
    · simp [h]
  · simp [hl]

theorem full_and (x i : ℕ) : digit x i &&& (B-1) = digit x i := by
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (digit_lt x i)]
end Friedland.Word
