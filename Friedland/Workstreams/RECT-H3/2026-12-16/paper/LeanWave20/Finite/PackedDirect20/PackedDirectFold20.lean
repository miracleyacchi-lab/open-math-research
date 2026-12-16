import PackedLaneDirect19
import PackedLabelsThin19

/-!
A coefficient word is loaded once per quotient row and arm, rather than
once per (row,label,arm). Each W-bit lane holds one full label bitset.
The inverse words are similarly cached once per label. These are checked
against the original trees; only the input to the XOR fold changes.
-/
namespace RectangularH3.QuotientBinary.Lanes.Direct20
open Binary (accum checkRange checked)
open FastBinary (Tree)

structure Arm where
  depth : Nat
  sparse : Nat
  coeff : Tree
  inverse : Tree

def sparseCheck (F : Arm) (W : Nat) : Bool :=
  F.sparse == spread W (2^(2^F.depth)-1) (2^F.depth) 0

def coeffCheck (F : Arm) (U : Tree) (W n q : Nat) : Bool :=
  checkRange (fun i => digit (F.coeff.at q) W i ==
    if i<n then U.at (q*n+i) else 0) (2^F.depth)

def inverseCheck (F : Arm) (U : Tree) (W n t : Nat) : Bool :=
  checkRange (fun i => digit (F.inverse.at t) W i == U.at (t*n+i)) n

def pick (F : Arm) (W q t : Nat) :=
  digit (fan W F.depth (F.inverse.at t &&&
    (((F.coeff.at q >>> t) &&& F.sparse) * (2^W-1)))) W 0

private theorem crop {f g : Nat → Nat} {d n : Nat} (hn : n≤d)
    (hf : ∀ i<d, f i = if i<n then g i else 0) :
    accum f d = accum g n := by
  suffices aux : ∀ m≤d, accum f m = accum g (min m n) by
    simpa [Nat.min_eq_right hn] using aux d (Nat.le_refl d)
  intro m
  induction m with
  | zero => intro; simp [accum]
  | succ m ih =>
    intro hm
    rw [accum,ih (by omega),hf m hm]
    by_cases h : m<n
    · rw [if_pos h,Nat.min_eq_left (by omega), Nat.min_eq_left (by omega),accum]
    · rw [if_neg h,Nat.min_eq_right (by omega), Nat.min_eq_right (by omega), Nat.xor_zero]

theorem pick_eq {F : Arm} {u uc : Tree} {W q t n : Nat} (hn : n≤2^F.depth)
    (ht : t<W) (hs : sparseCheck F W=true)
    (hc : coeffCheck F uc W n q=true) (hi : inverseCheck F u W n t=true) :
    pick F W q t =
      accum (fun i => if (uc.at (q*n+i)).testBit t then u.at (t*n+i) else 0) n := by
  unfold sparseCheck at hs
  unfold coeffCheck at hc
  unfold inverseCheck at hi
  rw [pick,eq_of_beq hs,fan_digit]
  apply crop hn
  intro i hi'
  have hmask := directMask_digit W (2^F.depth) (F.coeff.at q) t i ht hi'
  unfold directMask at hmask
  rw [Nat.zero_add,digit_and,hmask,
    eq_of_beq (checked hc _ hi')]
  by_cases h : i<n
  · rw [if_pos h,if_pos h]
    have hbound : digit (F.inverse.at t) W i < 2^W := Nat.mod_lt _ (Nat.two_pow_pos _)
    split
    · rw [Nat.and_two_pow_sub_one_of_lt_two_pow hbound,eq_of_beq (checked hi _ h)]
    · simp
  · simp [h]

#print axioms pick_eq
end RectangularH3.QuotientBinary.Lanes.Direct20
