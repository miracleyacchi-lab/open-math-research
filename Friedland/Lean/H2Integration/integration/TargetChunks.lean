import ChunkDot

/-! Read the Schur product target with a four-digit recurrence.
Every digit is reduced modulo 1009, including the final partial word. -/
namespace Friedland.Word.Numeric.TargetChunks

def blocks (d : Nat) : Nat → Nat → Nat
  | 0,r => targetBits r 0 d
  | n+1,r =>
    r%1024%1009 + 2^39 * (
      (r >>> 10)%1024%1009 + 2^39 * (
        (r >>> 20)%1024%1009 + 2^39 * (
          (r >>> 30)%1024%1009 + 2^39 * blocks d n (r >>> 40))))

theorem shift (r i j d : Nat) :
    targetBits (r >>> (10*i)) j d = targetBits r (i+j) d := by
  induction d generalizing j with
  | zero => rfl
  | succ d ih =>
    rw [targetBits, targetBits, ih, entry, entry, Nat.mul_add, Nat.shiftRight_add, Nat.add_assoc]

theorem blocks_eq (r i d n : Nat) :
    blocks d n (r >>> (10*i)) = targetBits r i (d+4*n) := by
  induction n generalizing i with
  | zero => exact shift r i 0 d
  | succ n ih =>
    rw [blocks, ← Nat.shiftRight_add r _ 40,
      show 10*i+40=10*(i+1+1+1+1) by omega, ih, Nat.mul_succ, ← Nat.add_assoc]
    simp only [targetBits, entry, Nat.mul_succ, ← Nat.shiftRight_add, Nat.add_assoc]

def target (w r : Nat) := blocks (w%4) (w/4) r

theorem target_eq (w r : Nat) : target w r = targetBits r 0 w := by
  have h := blocks_eq r 0 (w%4) (w/4)
  rw [Nat.mod_add_div, Nat.mul_zero, Nat.shiftRight_zero] at h
  exact h

def row (w : Nat) (a x y : Array Nat) (i : Nat) : Bool :=
  let z := target w (y[i]?.getD 0) + ChunkDot.run (lanes w 1023) (a[i]?.getD 0) x.toList
  z == 1009*((z/1009) &&& lanes w (2^29-1))

theorem product_ok (u v w : Nat) (a x y : Array Nat) (size : x.size = v)
    (h : scan (row w a x y) u = true) : productCheck u v w a x y = true := by
  have eq : row w a x y = ChunkDot.row w a x y := by
    funext i
    unfold row ChunkDot.row
    rw [target_eq]
  rw [eq] at h
  exact ChunkDot.product_ok u v w a x y size h

#print axioms shift
#print axioms blocks_eq
#print axioms target_eq
#print axioms product_ok
end Friedland.Word.Numeric.TargetChunks
