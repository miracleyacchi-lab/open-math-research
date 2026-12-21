import BandArmNormData01522
import BandArmMark0Rows18to241522
namespace RectangularH3.BandCoordinate1522.M0Norm.T18
open RectangularH3.BandCoordinate1522 RectangularH3.BandCoordinate1522.M0Norm
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (i : Fin 6) : Fin 24 := ⟨18+i.val, by omega⟩
private def qd : Array Nat := #[0x1271144612e60ed30e9410cf10a914ce0f9010b30b4912570fc7159310790b9f10970e1f11a608d71216136b11ca0c89155c12370edd119e09071031142c0e520d981121,0xf141161100b0f4f0b8010ef0d640f8c0d9d105d0bbf123d0e7312180f310c330b4e0de70fe30ae80d6810f40d9c0dfb13fc109a0df011ae0b52116b0f4e0ebf0b3c0c36,0xf7412780dde0afc0abb11a30e4e112d0d3e12ca0bf90e290ac810b80f540bb00a070f4c0ffc096b0c410d520c5f0cba0ef10e7c0cd212f90a090fc911f60b8d0a720b1a,0x14701e401a3024b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x1a100e3014600d700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0]
def q (i : Fin 6) (k : Fin 34) := (qd[i.val]! >>> (16*k.val)) % 65536
private theorem checks : ∀ (i : Fin 6), (∑ j : Fin 24, u (row i) j * aw j) =
    pack beta (List.ofFn (res (row i))) + 1009 * pack beta (List.ofFn (q i)) := by
  decide +kernel
theorem norm (i : Fin 6) (k : Fin 34) :
    (∑ j : Fin 24, (u (row i) j : ZMod 1009) * (am j k : ZMod 1009)) = (res (row i) k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => u (row i)) am (fun i => res (row i)) q aw aw_read
    (by
      intro i k
      calc
        _ ≤ ∑ _j : Fin 24, 1023*1023 := by
          apply Finset.sum_le_sum
          intro j _
          exact Nat.mul_le_mul (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))) (am_bound j k)
        _ < beta := by decide +kernel)
    (fun i => res_bound (row i))
    (by
      intro i k
      have hq : q i k < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_bound (row i) k
      change _ < 67108864
      omega)
    checks i k
theorem arm_part : ∀ (i : Fin 6) (k : Fin 34),
    M0R18.res (i : Fin 6) k = am (row i) k := by decide +kernel
#print axioms norm
#print axioms arm_part
end RectangularH3.BandCoordinate1522.M0Norm.T18
