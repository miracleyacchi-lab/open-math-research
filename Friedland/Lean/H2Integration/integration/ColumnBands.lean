import LinearDot

/-! Assemble the original packed certificates from adjacent column intervals.
Only Init and the elementary row checks are needed. -/
namespace Friedland.Word.Numeric.ColumnBands

def radix (k : Nat) := 2^(39*k)

theorem radix_succ (k : Nat) : radix (k+1) = 2^39 * radix k := by
  rw [radix, radix, Nat.mul_succ, Nat.add_comm, Nat.pow_add]

theorem lanes_lt (k b : Nat) (hb : b < 2^39) : lanes k b < radix k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    rw [lanes, radix_succ]
    have h := Nat.mul_le_mul_left (2^39) ih
    rw [Nat.mul_succ] at h
    omega

theorem lanes_add (k m b : Nat) :
    lanes (k+m) b = lanes k b + radix k * lanes m b := by
  induction k with
  | zero => simp [lanes,radix]
  | succ k ih =>
    rw [Nat.succ_add, lanes, ih, lanes, radix_succ, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

theorem cut (k m b z : Nat) (hb : b < 2^39) :
    z &&& lanes (k+m) b = (z &&& lanes k b) +
        radix k * ((z >>> (39*k)) &&& lanes m b) := by
  have hl := lanes_lt k b hb
  have hp : 0 < radix k := Nat.pow_pos (by decide)
  have h : (z &&& lanes k b) < radix k := Nat.lt_of_le_of_lt Nat.and_le_right hl
  have l : (z &&& lanes (k+m) b) % radix k = z &&& lanes k b := by
    rw [← Nat.mod_eq_of_lt h, radix, Nat.and_mod_two_pow, Nat.and_mod_two_pow,
      lanes_add, radix, Nat.add_mul_mod_self_left]
  have r : (z &&& lanes (k+m) b) / radix k = (z >>> (39*k)) &&& lanes m b := by
    rw [radix, ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_and_distrib,
      Nat.shiftRight_eq_div_pow (lanes _ _), lanes_add, ← radix, Nat.add_mul_div_left _ _ hp,
      Nat.div_eq_of_lt hl, Nat.zero_add]
  exact (Nat.mod_add_div _ (radix k)).symm.trans (by rw [l,r])

def ok (k z : Nat) : Bool := z == 1009 * ((z/1009) &&& lanes k (2^29-1))

theorem merge (k m x y : Nat) (hx : ok k x = true) (hy : ok m y = true) :
    ok (k+m) (x + radix k*y) = true := by
  let p := (x/1009) &&& lanes k (2^29-1)
  let q := (y/1009) &&& lanes m (2^29-1)
  have small : p < radix k := Nat.lt_of_le_of_lt Nat.and_le_right (lanes_lt _ _ (by decide))
  have pfix : (p &&& lanes k (2^29-1)) = p := by
    unfold p
    rw [Nat.and_assoc, Nat.and_self]
  have qfix : (q &&& lanes m (2^29-1)) = q := by
    unfold q
    rw [Nat.and_assoc, Nat.and_self]
  have eq : x + radix k*y = 1009*(p+radix k*q) := by
    have h₁ : x = 1009*p := eq_of_beq hx
    have h₂ : y = 1009*q := eq_of_beq hy
    rw [h₁, h₂, Nat.mul_add, Nat.mul_left_comm (radix k)]
  have lo : ((p+radix k*q) &&& lanes k (2^29-1)) = p := by
    have h : ((p+radix k*q) &&& lanes k (2^29-1)) < radix k :=
      Nat.lt_of_le_of_lt Nat.and_le_right (lanes_lt _ _ (by decide))
    rw [← Nat.mod_eq_of_lt h, radix, Nat.and_mod_two_pow, Nat.add_mul_mod_self_left,
      ← radix, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt (lanes_lt k (2^29-1) (by decide)), pfix]
  have hi : (p+radix k*q) >>> (39*k) = q := by
    rw [Nat.shiftRight_eq_div_pow, ← radix, Nat.add_mul_div_left _ _ (by exact Nat.pow_pos (by decide)),
      Nat.div_eq_of_lt small, Nat.zero_add]
  unfold ok
  rw [eq, Nat.mul_div_cancel_left _ (by decide), cut k m _ _ (by decide), lo, hi, qfix, beq_self_eq_true]

def band (s k : Nat) (z : Nat) := (z >>> (39*s)) &&& lanes k 1023

theorem band_cut (s k m z : Nat) :
    band s (k+m) z = band s k z + radix k * band (s+k) m z := by
  unfold band
  rw [cut k m _ _ (by decide), Nat.mul_add, Nat.shiftRight_add]

def run (s k r : Nat) : Nat → Nat → List Nat → Nat
  | 0,_,_ => 0
  | v+1,i,xs => entry r i * band s k (xs.head?.getD 0) + run s k r v (i+1) xs.tail

theorem run_add (s k m r v i : Nat) (xs : List Nat) :
    run s (k+m) r v i xs = run s k r v i xs + radix k * run (s+k) m r v i xs := by
  induction v generalizing i xs with
  | zero => simp only [run, Nat.mul_zero, Nat.add_zero]
  | succ v ih =>
    rw [run, run, run, band_cut, ih, Nat.mul_add, Nat.mul_left_comm (entry r i), Nat.mul_add (radix k)]
    omega

theorem same (k r v i : Nat) (xs : List Nat) :
    run 0 k r v i xs = LinearDot.run (lanes k 1023) r v i xs := by
  induction v generalizing i xs with
  | zero => rfl
  | succ v ih =>
    rw [run, LinearDot.run, ih, band, Nat.mul_zero, Nat.shiftRight_zero]

theorem targets_add (r s k m : Nat) :
    targetBits r s (k+m) = targetBits r s k + radix k * targetBits r (s+k) m := by
  induction k generalizing s with
  | zero => simp [targetBits,radix]
  | succ k ih =>
    rw [Nat.succ_add, targetBits, ih, targetBits, radix_succ, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc,
      Nat.add_comm 1 k, Nat.add_assoc (entry r s)]

theorem combine (p q r : Nat → Bool) (h : ∀ i, p i = true → q i = true → r i = true)
    (u : Nat) (hp : scan p u = true) (hq : scan q u = true) : scan r u = true := by
  induction u with
  | zero => rfl
  | succ u ih =>
    rw [scan, Bool.and_eq_true] at hp hq ⊢
    exact ⟨ih hp.1 hq.1, h u hp.2 hq.2⟩

def total (v : Nat) (a x : Array Nat) (i s k : Nat) :=
  run s k (a[i]?.getD 0) v 0 x.toList

theorem total_add (v : Nat) (a x : Array Nat) (i s k m : Nat) :
    total v a x i s (k+m) = total v a x i s k + radix k * total v a x i (s+k) m :=
  run_add _ _ _ _ _ _ _

def rows (v : Nat) (a x y : Array Nat) (s k i : Nat) :=
  ok k (targetBits (y[i]?.getD 0) s k + total v a x i s k)

theorem join (u v : Nat) (a x y : Array Nat) (s k m : Nat)
    (h : scan (rows v a x y s k) u = true)
    (t : scan (rows v a x y (s+k) m) u = true) :
    scan (rows v a x y s (k+m)) u = true := by
  refine combine _ _ _ ?_ u h t
  intro i hi ti
  unfold rows at *
  rw [targets_add, total_add, Nat.add_add_add_comm, ← Nat.mul_add]
  exact merge _ _ _ _ hi ti

theorem product (u v w : Nat) (a x y : Array Nat)
    (h : scan (rows v a x y 0 w) u = true) : productCheck u v w a x y = true := by
  apply LinearDot.product_ok
  have eq : rows v a x y 0 w = LinearDot.row v w a x y := by
    funext i
    rw [rows, total, same]
    rfl
  exact eq ▸ h

#print axioms merge
#print axioms run_add
#print axioms join
#print axioms product
end Friedland.Word.Numeric.ColumnBands
