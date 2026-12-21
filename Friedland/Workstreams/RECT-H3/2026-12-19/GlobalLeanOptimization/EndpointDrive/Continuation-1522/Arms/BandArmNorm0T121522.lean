import BandArmNormData01522
import BandArmMark0Rows12to181522
namespace RectangularH3.BandCoordinate1522.M0Norm.T12
open RectangularH3.BandCoordinate1522 RectangularH3.BandCoordinate1522.M0Norm
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (i : Fin 6) : Fin 24 := ⟨12+i.val, by omega⟩
private def qd : Array Nat := #[0x530000000000000087000000000000000001d10000000000000000000000000000000000000000000001f7000000000000000000000000000000000000000000000000,0x11c412ff0fc50d930f4711c80dc111b50fbc17340e050fb20b2a12000f2b0e0b0e5213df13c60b700e4b0f880f07108f1188106f0de410660a460e1f10ed0b230e350dfe,0x105314b612de11160c0513360fcd12ed10f2121a0ace10750e51151d114110501036113114400bec10a20f4c10cf0f3d140d11750d44123f0c010f54135f0fbb0d2c0da8,0xfee111d0f350be50d6a0ef30b260ded0dd40dd10a6f0c270c0b0eb80a020b710ae40cfa0e5809260d0011350d1e0bc60d980e9108d20f4e08430ba60d850d3c0dd30ac5,0xef60e3a0e4f08a40adf0ce20dc20e070c5b0f0b0b040ca308d30eec0ad1076b0b080c270d9e05de0a8d0a22098f092a0d0d0bb109360e0905840bd40dc307a10a3b0bac,0x1202157012b00e880f1d12cb10db12f80ff813b50d7e108b0f771434100c0e4d0dee10a710ff0ad80f7312d5103f0f04130910fe0b9314110b2b0f72114e0e110dd70e19]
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
    M0R12.res (i : Fin 6) k = am (row i) k := by decide +kernel
#print axioms norm
#print axioms arm_part
end RectangularH3.BandCoordinate1522.M0Norm.T12
