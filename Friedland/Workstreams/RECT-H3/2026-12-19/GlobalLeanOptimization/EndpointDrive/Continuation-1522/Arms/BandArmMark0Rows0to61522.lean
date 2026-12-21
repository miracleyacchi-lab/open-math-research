import BandArmNWords1522
namespace RectangularH3.BandCoordinate1522
open RectangularH3.BandCoordinate1458
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
namespace M0R0
def row (i : Fin 6) : Fin 24 := ⟨0+i.val, by omega⟩
private def resData : Array Nat := #[0x1460bb56bf053aae5a07509ba399468ee46a56a620c460b8c85f5a390988eff6d39a8fcab414737317d06,0x826e6bcc7805c1ad777478e624a8b2217aff1654d5e5e918996acdaf2462b5a7204b476011bdb8235bf28,0x1da9a1af0405af323b567869c08c2a0fcfc84e6c5b74ec26ab884265e6f169956addd24ee90c74201903e,0xdef4b5a252c51431f10d10f32b7d9e9ec18a632adc466b0a197b4acd01cd1a5b104f1248abe87e561a30,0x1a05aa5508c0000000,0xd7d8985400000000000000000]
private def quoData : Array Nat := #[0x3c702710314021e026f00b5032e045c03d201d7024404640517031a048b0379027402a2040d038905750589047505a6051003d102ba039d0033046704ac041a0403036c,0x2ea04020603054b058b05e9059203fa067106d903ee06e80307082603d3060602d2041805a8074702cf01220424057b05a9061a045b041a05a404b6072f04b204250740,0x43b043701ad02ea045302e2058b0495050a02bd059705b9031403ea020f02e704b20409024104b402ce063c03b504a002d9014c054604da04f6044a01aa029b0228045b,0x0,0x0,0x0]
def res (i : Fin 6) (k : Fin 34) : Nat := (resData[i.val]! >>> (10*k.val)) % 1024
def quo (i : Fin 6) (k : Fin 34) : Nat := (quoData[i.val]! >>> (16*k.val)) % 65536
private theorem res_fit : ∀ i k, res i k < 1009 := by decide +kernel
private theorem packed : ∀ i, (∑ w : Fin 51, wt 0 (row i) w * word w) =
    pack beta (List.ofFn (res i)) + 1009 * pack beta (List.ofFn (quo i)) := by decide +kernel
theorem exact_arm (i : Fin 6) (k : Fin 34) :
    (∑ w : Fin 51, (wt 0 (row i) w : ZMod 1009) * (nn w k : ZMod 1009)) = (res i k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => wt 0 (row i)) nn res quo word words_read
    (fun i => raw_fit 0 (row i)) res_fit
    (by
      intro i k
      have hq : quo i k < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_fit i k
      change _ < 67108864
      omega)
    packed i k
#print axioms exact_arm
end M0R0
end RectangularH3.BandCoordinate1522
