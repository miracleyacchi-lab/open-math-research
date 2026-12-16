import Lean.Elab.Tactic.Omega
import Lean.Elab.Tactic.Decide

/-!
# The arithmetic atlas of the lower divisible seam

Only natural-number operations. The five exclusions are explicit keys,
not a catch-all exception predicate. The proof checks one first axis at a
time, before importing any tangent-space modules.
-/
namespace RectangularH3.Packet.Atlas

def hard (a b c : Nat) : Bool :=
  (a == 13 && ((b == 57 && c == 100) || (b == 60 && c == 106) ||
    (b == 62 && c == 108) || (b == 63 && c == 112))) ||
  (a == 14 && b == 62 && c == 109)

def qAt (c m : Nat) : Nat :=
  let e := c-m-m
  (m+e-1)/e

def cut (b c r m q : Nat) : Bool :=
  decide (b ≤ m+m) && decide (m < b) && decide (m ≤ b) &&
  decide (m+m ≤ c) && decide (m+m ≤ r) && decide (0 < q) &&
  decide (m ≤ (c-m-m)*q) && decide (q*(m+m-b+1) ≤ b-m) &&
  decide (q*(m+m-b+1) ≤ m) && decide ((b-m)*(c-m-m) ≤ r-m-m + m*(m+m-b))

def rank (a b c : Nat) : Nat :=
  let z := a+b+c-2
  (a*b*c+z-1)/z

def key (a b c : Nat) : Bool :=
  let r := rank a b c
  if r % a == 0 then
    let m := r / a
    hard a b c || cut b c r m (qAt c m)
  else true

def every (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => p n && every p n

theorem every_ok {p : Nat → Bool} {n : Nat} (h : every p n = true)
    (i : Nat) (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [every,Bool.and_eq_true] at h
    by_cases he : i = n
    · exact he.symm ▸ h.1
    exact ih h.2 (by omega)

def width (a b : Nat) : Bool :=
  let l := a+b-2
  every (fun j => key a b (l+5+j)) (l-10)

def row (a : Nat) : Bool :=
  every (fun i => width a (a+i)) (65-a)

theorem keys_of_row {a b c : Nat} (hr : row a = true)
    (hab : a ≤ b) (hb : b ≤ 64)
    (hc : a+b-2+5 ≤ c) (hu : c+6 ≤ 2*(a+b-2)) :
    key a b c = true := by
  unfold row at hr
  have hw := every_ok hr (b-a) (by omega)
  change width a (a+(b-a)) = true at hw
  rw [Nat.add_sub_of_le hab] at hw
  unfold width at hw
  have hk := every_ok hw (c-(a+b-2+5)) (by omega)
  change key a b (a+b-2+5+(c-(a+b-2+5))) = true at hk
  rwa [Nat.add_sub_of_le hc] at hk

set_option maxRecDepth 3000
set_option maxHeartbeats 850000
theorem row13 : row 13 = true := by decide +kernel
theorem row14 : row 14 = true := by decide +kernel
theorem row15 : row 15 = true := by decide +kernel
theorem row16 : row 16 = true := by decide +kernel
theorem row17 : row 17 = true := by decide +kernel
theorem row18 : row 18 = true := by decide +kernel
theorem row19 : row 19 = true := by decide +kernel
theorem row20 : row 20 = true := by decide +kernel
theorem row21 : row 21 = true := by decide +kernel
theorem row22 : row 22 = true := by decide +kernel
theorem row23 : row 23 = true := by decide +kernel
theorem row24 : row 24 = true := by decide +kernel

theorem through24 {a : Nat} (ha : 13 ≤ a) (ha' : a ≤ 24) : row a = true := by
  have hk : a=13 ∨ a=14 ∨ a=15 ∨ a=16 ∨ a=17 ∨ a=18 ∨ a=19 ∨ a=20 ∨ a=21 ∨ a=22 ∨ a=23 ∨ a=24 := by omega
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  · exact row23
  · exact row24

#print axioms through24
end RectangularH3.Packet.Atlas
