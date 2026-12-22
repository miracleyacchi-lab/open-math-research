import PackedMatMul1312

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open scoped BigOperators

def bandRead10_1858 (a : Array Nat) (i j : Nat) : Nat := ((a[i]! >>> (10*j)) % 1024) % 1009
def bandRead26_1858 (a : Array Nat) (i j : Nat) : Nat := ((a[i]! >>> (26*j)) % 67108864) % 1009
def bandRead16_1858 (a : Array Nat) (i j : Nat) : Nat := (a[i]! >>> (16*j)) % 65536

/-- Shared exact integer packed multiplication for every concrete donor,
normalization and reader matrix with at most 64 inner columns. -/
theorem band91_shared_product1858 {m k n : ℕ} (hk : k ≤ 64)
    (A B R Q : Array Nat)
    (hB : ∀ i : Fin k, pack 67108864 (List.ofFn (fun j : Fin n => bandRead26_1858 B i.val j.val)) = B[i.val]!)
    (hPack : ∀ i : Fin m,
      (∑ t : Fin k, bandRead10_1858 A i.val t.val * B[t.val]!) =
        pack 67108864 (List.ofFn (fun j : Fin n => bandRead10_1858 R i.val j.val)) +
          1009 * pack 67108864 (List.ofFn (fun j : Fin n => bandRead16_1858 Q i.val j.val)))
    (i : Fin m) (j : Fin n) :
    (∑ t : Fin k, (bandRead10_1858 A i.val t.val : ZMod 1009) * (bandRead26_1858 B t.val j.val : ZMod 1009)) =
      (bandRead10_1858 R i.val j.val : ZMod 1009) :=
  zmod_matmul_of_exact_packed_rows1312 (B:=67108864) (p:=1009) (by decide)
    (fun (i : Fin m) (t : Fin k) => bandRead10_1858 A i.val t.val)
    (fun (t : Fin k) (j : Fin n) => bandRead26_1858 B t.val j.val)
    (fun (i : Fin m) (j : Fin n) => bandRead10_1858 R i.val j.val)
    (fun (i : Fin m) (j : Fin n) => bandRead16_1858 Q i.val j.val)
    (fun t => B[t.val]!) hB
    (by
      intro i j
      calc
        _ ≤ ∑ _t : Fin k, 1008 * 1008 := by
          apply Finset.sum_le_sum
          intro t _
          exact Nat.mul_le_mul
            (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 1009)))
            (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 1009)))
        _ = k * (1008*1008) := by simp
        _ ≤ 64 * (1008*1008) := Nat.mul_le_mul_right _ hk
        _ < 67108864 := by decide +kernel)
    (fun i j => Nat.mod_lt _ (by decide))
    (by
      intro i j
      have hq : bandRead16_1858 Q i.val j.val < 65536 := Nat.mod_lt _ (by decide)
      have hr : bandRead10_1858 R i.val j.val < 1009 := Nat.mod_lt _ (by decide)
      omega)
    hPack i j

#print axioms band91_shared_product1858
end RectangularH3.LowDeficit.BAND
