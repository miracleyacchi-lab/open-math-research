import BandArmNormData01522
import BandArmMark0Rows6to121522
namespace RectangularH3.BandCoordinate1522.M0Norm.T6
open RectangularH3.BandCoordinate1522 RectangularH3.BandCoordinate1522.M0Norm
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (i : Fin 6) : Fin 24 := ⟨6+i.val, by omega⟩
private def qd : Array Nat := #[0xa1d0d760a840843094f0c2e099f0d4709e40cd207260af209b20c6a0a79085a09e40a430b4d05970a170c340b2b08770cf10b7709150c4406200ace0c3a09c6072f0830,0x1262160111e7100a104515f210a314840fe013980cee0f360f77138d0f380f8a0e64102c11c60bae101013be10900e65132114580e2d17620c6411ae130512930ffe0f76,0xf9e0f9f0dcf0c6e0e1510f50cae10190d1610540a090d850bf711d20d6e0b1a09870f040fca08b20dab0cdb0dc30e0b10210f7c0d790e9b08cc0d260ea10ae50b6b0b63,0x107712b80f260a850e1e11e11103114d0e4e0f690ce90e3c0b9d11f80eb30be80c1d0f52107708db0d990e210e2b0c2f110010e60c3d12fc0a860ef5113b0cf30d6c0c3d,0x1204177e1346113e0de413cd121616a1101811180be2111d1207172d12e40faa0fce0fe511330b8d10ab121a11de0cfb179616010f4e16060c9513ff143711100e420fe4,0x145c156d11560e480db515560dd312c70e67167d0d7510720df514b1117a0eec0c7f13a013990b20112d0f3311fc135b1267117c115d132a0b5a0e8c12930df60ca70e71]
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
    M0R6.res (i : Fin 6) k = am (row i) k := by decide +kernel
#print axioms norm
#print axioms arm_part
end RectangularH3.BandCoordinate1522.M0Norm.T6
