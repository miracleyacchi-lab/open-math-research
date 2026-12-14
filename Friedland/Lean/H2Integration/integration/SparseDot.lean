import Window

/-! Skip a zero suffix in a base-1024 row. The unmodified row is used
for each coefficient. No sparsity, width or canonical encoding hypothesis
is required. -/
namespace Friedland.Word.Numeric.Sparse

theorem entry_low (r i : Nat) :
    entry r i = (r % 2^(10*(i+1)) / 2^(10*i)) % 1009 := by
  unfold entry
  rw [Nat.shiftRight_eq_div_pow, Nat.mul_succ, Nat.pow_add, Nat.mod_mul_right_div_self]

theorem skip (w : Nat) (x : Array Nat) (r n k : Nat)
    (le : k ≤ n) (packed : r % 2^(10*n) < 2^(10*k)) :
    dot w x r n = dot w x r k := by
  induction n with
  | zero =>
    have : k = 0 := by omega
    subst k
    rfl
  | succ i ih =>
    by_cases h : k = i+1
    · subst k
      rfl
    have lt : k ≤ i := by omega
    have small : r % 2^(10*(i+1)) < 2^(10*i) :=
      Nat.lt_of_lt_of_le packed (Nat.pow_le_pow_right (by decide) (by omega))
    have low : r % 2^(10*i) = r % 2^(10*(i+1)) := by
      calc
        _ = r % 2^(10*(i+1)) % 2^(10*i) :=
          (Nat.mod_mod_of_dvd r (Nat.pow_dvd_pow 2 (by omega))).symm
        _ = _ := Nat.mod_eq_of_lt small
    rw [dot, entry_low, Nat.div_eq_of_lt small, Nat.zero_mod, Nat.zero_mul, Nat.add_zero]
    exact ih lt (low.symm ▸ packed)

theorem dot_le (w : Nat) (x : Array Nat) (r s n : Nat) (h : s ≤ n) :
    dot w x r s ≤ dot w x r n := by
  induction n with
  | zero =>
    have : s = 0 := by omega
    subst s
    exact Nat.le_refl _
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le h with e | l
    · subst s; exact Nat.le_refl _
    · rw [dot]
      exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)

/-- Skip a whole interval iff its base-1024 digits are zero. Widths
beyond the chosen recursion depth use the exact dense difference. -/
def go (w : Nat) (x : Array Nat) (r : Nat) : Nat → Nat → Nat → Nat
  | 0,s,n => dot w x r n - dot w x r s
  | fuel+1,s,n =>
    if Nat.blt (r % (1 <<< (10*n))) (1 <<< (10*s)) then 0
    else if n == s+1 then entry r s * atRow x w s
    else
      let k := (s+n)/2
      go w x r fuel s k + go w x r fuel k n

theorem go_eq (w : Nat) (x : Array Nat) (r fuel s n : Nat) (le : s ≤ n) :
    dot w x r s + go w x r fuel s n = dot w x r n := by
  induction fuel generalizing s n with
  | zero => exact Nat.add_sub_of_le (dot_le _ _ _ _ _ le)
  | succ fuel ih =>
    rw [go]
    simp only [Nat.one_shiftLeft, Nat.blt_eq, beq_iff_eq]
    split
    · rename_i h
      exact (skip w x r n s le h).symm
    split
    · rename_i h
      subst n; rw [dot]
    · rw [← Nat.add_assoc, ih s ((s+n)/2) (by omega), ih _ _ (by omega)]

def row (n : Nat) (a x : Array Nat) (i : Nat) : Bool :=
  let z := (1008 <<< (39*i)) + go n x (a[i]?.getD 0) 14 0 n
  z == 1009*((z/1009) &&& lanes n (2^29-1))

theorem row_eq (n : Nat) (a x : Array Nat) : row n a x = test n a x := by
  funext i
  unfold row test
  have eq := go_eq n x (a[i]?.getD 0) 14 0 n (Nat.zero_le _)
  rw [dot, Nat.zero_add] at eq
  rw [eq]
def part (n : Nat) (a x : Array Nat) (s k : Nat) :=
  scan (fun i => row n a x (s+i)) k

theorem part_ok (n : Nat) (a x : Array Nat) (s k : Nat)
    (h : part n a x s k = true) : window n a x s k = true := by
  unfold part at h
  rw [row_eq] at h
  exact h

theorem check_ok (n : Nat) (a x : Array Nat)
    (h : scan (row n a x) n = true) : check n a x = true := by
  rw [row_eq] at h
  exact h

#print axioms entry_low
#print axioms skip
#print axioms dot_le
#print axioms go_eq
#print axioms row_eq
#print axioms part_ok
#print axioms check_ok
end Friedland.Word.Numeric.Sparse
