import G29PackedProductRow

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed

private abbrev base : Nat := 2^32

/-- Fixed-width radix recovery, independent of any large table. -/
theorem band_pack_div_digits1139 {B : Nat} (z n : Nat) :
    pack B (List.ofFn fun i : Fin n => z / B^i.val % B) = z % B^n := by
  induction n generalizing z with
  | zero => simp only [List.ofFn_zero,pack_nil,pow_zero,Nat.mod_one]
  | succ n ih =>
      simp only [List.ofFn_succ,pack_cons,Fin.val_zero,pow_zero,Nat.div_one,Fin.val_succ]
      simp only [pow_succ', ← Nat.div_div_eq_div_mul]
      rw [ih (z/B)]
      exact Nat.mod_mul.symm

def bandWideMask1139 (n : Nat) := pack base (List.replicate n (2^10-1))

private theorem mask_bit_zero (n j k : Nat) (hk : 10≤k) (hu : k<32) :
    (bandWideMask1139 n).testBit (32*j+k) = false := by
  induction n generalizing j with
  | zero => simp [bandWideMask1139]
  | succ n ih =>
      change ((2^10-1) + (2^32)*bandWideMask1139 n).testBit (32*j+k) = false
      rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ (by decide : 2^10-1 < 2^32)]
      cases j with
      | zero =>
          simp only [Nat.mul_zero,zero_add,if_pos hu,Nat.testBit_two_pow_sub_one]
          exact decide_eq_false (not_lt_of_ge hk)
      | succ j =>
          rw [if_neg (by omega : ¬32*(j+1)+k<32)]
          rw [show 32*(j+1)+k-32=32*j+k by omega]
          exact ih j

/-- One exact bitwise-and identity supplies both radix recovery and the
ten-bit bound used for the no-carry proof. -/
theorem band_read_wide_mask1139 {n z : Nat} (h : z &&& bandWideMask1139 n = z) :
    (pack base (List.ofFn fun i : Fin n => z / base^i.val % base) = z) ∧
      (∀ i : Fin n, z / base^i.val % base < 1024) := by
  have hb : bandWideMask1139 n < base^n := by
    unfold bandWideMask1139
    simpa only [List.length_replicate] using
      (pack_lt_pow (B:=base) (xs:=List.replicate n (2^10-1)) (by
        intro d hd
        rw [List.mem_replicate] at hd
        rw [hd.2]
        decide))
  have hz : z ≤ bandWideMask1139 n := by
    rw [← h]
    exact Nat.and_le_right
  refine ⟨?_,?_⟩
  · rw [band_pack_div_digits1139, Nat.mod_eq_of_lt (hz.trans_lt hb)]
  · intro j
    change z / base^j.val % base < 2^10
    apply Nat.lt_pow_two_of_testBit
    intro k hk
    rw [show base^j.val = 2^(32*j.val) by rw [pow_mul], Nat.testBit_mod_two_pow]
    by_cases ht : k<32
    · simp only [decide_eq_true ht, Bool.true_and, Nat.testBit_div_two_pow]
      have hz' := congrArg (fun y : Nat => y.testBit (k+32*j.val)) h
      have hm : (bandWideMask1139 n).testBit (k+32*j.val) = false := by
        rw [Nat.add_comm]
        exact mask_bit_zero n j.val k hk ht
      simpa only [Nat.testBit_and,hm,Bool.and_false] using hz'.symm
    · simp [ht]

#print axioms band_pack_div_digits1139
#print axioms band_read_wide_mask1139
end RectangularH3.LowDeficit.BAND
