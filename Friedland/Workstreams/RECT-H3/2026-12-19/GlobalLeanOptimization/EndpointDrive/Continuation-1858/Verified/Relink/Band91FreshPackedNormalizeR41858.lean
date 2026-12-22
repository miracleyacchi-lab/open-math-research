import Band91InitialArmPacked1818
import BandNormalizedKernelBridge1200

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def band91NormRead10_1858 (a : Array Nat) (i j : Nat) : Nat :=
  ((a[i]! >>> (10*j)) % 1024) % 1009

def band91NormRead15_1858 (a : Array Nat) (i j : Nat) : Nat :=
  (a[i]! >>> (15*j)) % 32768

theorem band91_fresh_normalized_rows1858 (t : Fin 134) (U R Q : Array Nat)
    (w : Fin 24 → Nat)
    (hReads : ∀ k, pack betaArm1818 (List.ofFn (armRawNat1818 t k)) = w k)
    (hPacked : ∀ i : Fin 24,
      (∑ k : Fin 24, band91NormRead10_1858 U i.val k.val * w k) =
        pack betaArm1818 (List.ofFn (fun v : Fin 35 => band91NormRead10_1858 R i.val v.val)) +
          1009 * pack betaArm1818 (List.ofFn (fun v : Fin 35 => band91NormRead15_1858 Q i.val v.val)))
    (i : Fin 24) (j : Fin 35) :
    (∑ k : Fin 24, (band91NormRead10_1858 U i.val k.val : ZMod 1009) * armPhysical1818 t k j) = (band91NormRead10_1858 R i.val j.val : ZMod 1009) := by
  have e := zmod_matmul_of_exact_packed_rows1312 (B:=betaArm1818) (p:=1009) (by decide)
    (fun p k : Fin 24 => band91NormRead10_1858 U p.val k.val) (armRawNat1818 t)
    (fun (p : Fin 24) (k : Fin 35) => band91NormRead10_1858 R p.val k.val)
    (fun (p : Fin 24) (k : Fin 35) => band91NormRead15_1858 Q p.val k.val) w hReads
    (by
      intro p k
      calc
        _ ≤ ∑ _l : Fin 24, 1008 * 1008 := by
          apply Finset.sum_le_sum
          intro l _
          exact Nat.mul_le_mul
            (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 1009)))
            (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 1009)))
        _ < betaArm1818 := by decide +kernel)
    (fun p k => Nat.mod_lt _ (by decide))
    (by
      intro p k
      have hq : band91NormRead15_1858 Q p.val k.val < 32768 := Nat.mod_lt _ (by decide)
      have hr : band91NormRead10_1858 R p.val k.val < 1009 := Nat.mod_lt _ (by decide)
      change _ < 33554432
      omega)
    hPacked i j
  simpa only [armRawNat_cast1818] using e

def band91NormalizeLeft1858 (U : Array Nat) : Matrix (Fin 24) (Fin 24) (ZMod 1009) :=
  fun i j => (band91NormRead10_1858 U i.val j.val : ZMod 1009)

def band91NormalizePhysical1858 (t : Fin 134) : Matrix (Fin 24) (Fin 35) (ZMod 1009) := armPhysical1818 t

theorem band91_fresh_reconstruct_of_rows1858 (t : Fin 134) (U R : Array Nat)
    (N : Matrix (Fin 35) (Fin 11) (ZMod 1009))
    (e : Fin 24 ⊕ Fin 11 ≃ Fin 35)
    (hRows : ∀ (i : Fin 24) (j : Fin 35), (∑ k : Fin 24, (band91NormRead10_1858 U i.val k.val : ZMod 1009) * armPhysical1818 t k j) = (band91NormRead10_1858 R i.val j.val : ZMod 1009))
    (hfree : N.submatrix (fun f => e (.inr f)) id = 1)
    (hpiv : ∀ p q, (band91NormRead10_1858 R p.val (e (.inl q)).val : ZMod 1009) = (1 : Matrix (Fin 24) (Fin 24) (ZMod 1009)) p q)
    (hrel : ∀ p q, (band91NormRead10_1858 R p.val (e (.inr q)).val : ZMod 1009) = -N (e (.inl p)) q)
    (x : Fin 35 → ZMod 1009) (hx : Matrix.mulVec (armPhysical1818 t) x = 0) :
    N.mulVec (fun f => x (e (.inr f))) = x := by
  have hm (i : Fin 24) (j : Fin 35) :
      (band91NormalizeLeft1858 U * band91NormalizePhysical1858 t) i j = _ :=
    (Matrix.mul_apply (M:=band91NormalizeLeft1858 U) (N:=band91NormalizePhysical1858 t) (i:=i) (k:=j)).trans (hRows i j)
  have hn (p : Fin 24) (j : Fin 24 ⊕ Fin 11) :
      (band91NormalizeLeft1858 U * band91NormalizePhysical1858 t) p (e j) =
        j.elim (fun q => (1 : Matrix (Fin 24) (Fin 24) (ZMod 1009)) p q) (fun q => -N (e (.inl p)) q) := by
    cases j with
    | inl q => exact (hm p (e (.inl q))).trans (hpiv p q)
    | inr q => exact (hm p (e (.inr q))).trans (hrel p q)
  exact kernel_reconstruct_of_normalized_table1200 (band91NormalizePhysical1858 t) N (band91NormalizeLeft1858 U) e hfree hn x hx

#print axioms band91_fresh_normalized_rows1858
#print axioms band91_fresh_reconstruct_of_rows1858
end RectangularH3.LowDeficit.BAND
