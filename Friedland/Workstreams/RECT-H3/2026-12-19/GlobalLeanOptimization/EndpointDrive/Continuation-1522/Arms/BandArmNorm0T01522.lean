import BandArmNormData01522
import BandArmMark0Rows0to61522
namespace RectangularH3.BandCoordinate1522.M0Norm.T0
open RectangularH3.BandCoordinate1522 RectangularH3.BandCoordinate1522.M0Norm
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (i : Fin 6) : Fin 24 := ⟨0+i.val, by omega⟩
private def qd : Array Nat := #[0xdea0f4e0e0b0c4d0d0f0f440a460e360cb70e0b09cf0da30acb0d850a780a970bda0dfb0f8708e90bc60b4a0b3a0cbe0d490c020a310cbf07880ad20d370b630b2f0b13,0x10a7130610720ea50c2512240ce710350dc70e7f099d10320c3911ad0eec0ca80d8b0e9512ed0aee0fab0fe80e590df8142b101f103913510a250db712ec10d10cc50d76,0x13411651148b12c6125f18d8125515c11370134e0dbc14ab10cc169e13080fde0e1a132016270c81114711a4111c116416b0157e0f8c165c0d1f0fe41516143f10580f6a,0xf4611cf0ca608b70c3c0dc30c900ed10a120e4b090c09f20af20eef0c730b460af10d230cb5082e0ad30e4d0c2b09b30ee80e7a0b3f0e0c096b0dff0d7a0a0e0a3908f8,0xf83108e0eb308a40aa60e8f0ca70da20b6e0f370a880bf609280f6d0bec0bf00ba70d970f2808220b510bc50d940b590da60d730ad010a608f00e7d0e860c560ae40b16,0xe8510d40d4a0be20bc20e4b0d8b10b20cba10a20ac30c340bbf10f20d670ab30c4a0e450ef5094b0d4f0fb50caa0bcd10370e270b99116608320c2e1036092d0c020d23]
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
    M0R0.res (i : Fin 6) k = am (row i) k := by decide +kernel
#print axioms norm
#print axioms arm_part
end RectangularH3.BandCoordinate1522.M0Norm.T0
