import Packed5WideCore

/-! Carry-free verification for 12-bit GF(5) lanes.  Each inverse word
requires one mask comparison, rather than one test per target coordinate.
The quotient word is recovered from the packed product and is not trusted. -/
namespace RectangularH3.OrbitFixed28.Lanes
open Packed5

def digit (w j : Nat) := (w >>> (12*j)) % 4096

theorem digit_succ (w j : Nat) : digit w (j+1) = digit (w / 4096) j := by
  unfold digit
  rw [Nat.mul_succ, Nat.add_comm (12*j), Nat.shiftRight_add, Nat.shiftRight_eq_div_pow w 12]

/-- A word under a repeated b-mask expands exactly, with no high garbage.
The mask itself need not contain a contiguous run of bits. -/
theorem unpack {b w n : Nat} (hb : b < 4096)
    (hm : w &&& pack 4096 n (fun _ => b) = w) :
    w = pack 4096 n (digit w) ∧ ∀ j, j < n → digit w j ≤ b := by
  induction n generalizing w with
  | zero =>
    rw [pack, Nat.and_zero] at hm
    exact ⟨hm.symm, fun j hj => (Nat.not_lt_zero _ hj).elim⟩
  | succ n ih =>
    let M := pack 4096 n (fun _ => b)
    change (w &&& (b + 4096 * M)) = w at hm
    have lo := congrArg (fun v : Nat => v % 2^12) hm
    change (w &&& (b + 4096 * M)) % 2^12 = _ at lo
    rw [Nat.and_mod_two_pow] at lo
    change w % 4096 &&& ((b + 4096 * M) % 4096) = w % 4096 at lo
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb] at lo
    have hl : w % 4096 ≤ b := lo ▸ Nat.and_le_right
    have hi := congrArg (fun v : Nat => v >>> 12) hm
    change (w &&& (b + 4096 * M)) >>> 12 = w >>> 12 at hi
    rw [Nat.shiftRight_and_distrib, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow] at hi
    change w/4096 &&& ((b + 4096 * M)/4096) = w/4096 at hi
    rw [Nat.add_mul_div_left _ _ (by decide : 0 < 4096), Nat.div_eq_of_lt hb, Nat.zero_add] at hi
    obtain ⟨hu, hv⟩ := ih hi
    constructor
    · rw [pack]
      simp only [digit_succ]
      rw [← hu]
      exact (Nat.mod_add_div w 4096).symm
    · intro j hj
      cases j with
      | zero => exact hl
      | succ j => rw [digit_succ]; exact hv j (Nat.lt_of_succ_lt_succ hj)

theorem unit {n t : Nat} (ht : t < n) :
    pack 4096 n (fun j => if t = j then 1 else 0) = 4096^t := by
  induction n generalizing t with
  | zero => exact (Nat.not_lt_zero _ ht).elim
  | succ n ih =>
    cases t with
    | zero => simp [pack, pack_const_zero]
    | succ t =>
      simp only [pack, Nat.succ_ne_zero, if_false, Nat.succ.injEq, Nat.zero_add]
      rw [ih (Nat.lt_of_succ_lt_succ ht), Nat.pow_succ, Nat.mul_comm]

def ok (x t mask : Nat) : Bool :=
  let q := (x-4096^t)/5
  (x == 4096^t+5*q) && ((q &&& mask) == q)

theorem checked {f : Nat → Nat} {n t x : Nat}
    (ht : t < n) (hx : x = pack 4096 n f)
    (hf : ∀ j, j < n → f j < 4096)
    (ho : ok x t (pack 4096 n (fun _ => 511)) = true) :
    ∀ j, j < n → f j % 5 = if t = j then 1 else 0 := by
  let q := (x-4096^t)/5
  change ((x == 4096^t+5*q) && ((q &&& pack 4096 n (fun _ => 511)) == q)) = true at ho
  rw [Bool.and_eq_true] at ho
  have he : x = 4096^t+5*q := eq_of_beq ho.1
  obtain ⟨hu, hv⟩ := unpack (w:=q) (by decide : 511 < 4096) (eq_of_beq ho.2)
  have h : pack 4096 n f =
      pack 4096 n (fun j => (if t = j then 1 else 0) + 5 * digit q j) := by
    rw [pack_add, pack_mul, unit ht, ← hu, ← hx, he]
  intro j hj
  have hd := pack_inj_bounded (by decide : 0 < 4096) hf
    (fun i hi => by have := hv i hi; split <;> omega) h j hj
  rw [hd, Nat.add_mul_mod_self_left]
  split <;> rfl

#print axioms unpack
#print axioms checked
end RectangularH3.OrbitFixed28.Lanes
