import BandMixedFoldedData1522
import GaleDonorElimination1522
import PackedMatMul1312

namespace RectangularH3.BandCoordinate.Mixed1522
open Gale Matrix RectangularH3.Packet.G29Packed
open scoped BigOperators
namespace N90T0
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
abbrev β : Nat := 2^28
def uTape : Nat := 0x6505e25b87392d6e38e6dd47c7b7b684b6b65f92d8b2218cd76a674ae670b97ddabaeecd3add76deaf44e39ad1741c42363fcf2d55925c2a88b66d48c9c6f4df6690ee5b79f390e6b96156769d27c6c581fb05280e23e03c98fe8ea53f0faaa1c8093f46e53855caf5481125e29d02db998ae973d741d17960bdfcef214a3e16e44fd6eab616bd5deb820c0d575cde555584df30851ff9a43e18a05bf15b6ac9dda60ec7af1d846186aab56bec019e93066a2291d6a74f277cccf9d0d4aaf8348a7c50f0c60d33a9aa59f98803f87566595a59b86acc845ab3cbc1cf376962d0a3553741d0e6582ba79bae03b9d27e88724c242aa04b43aa348063ce5ba227adb34bb5cd30af2c997707086e4b9ee9f942ca0fc1067227001bb4c866a8e00b06d234fc2eb451ff0a8304be48
def vTape : Nat := 0x46262b657c8e78512a77ba215560d6056adb8171d3a588fc2d9a1cf7ba3179c7421dc71ff227ed2ddc87719d8997d3a0d5d08dafb00195a78705b06c4f37f925091d8831c3cab4c40f7c92c49b39449b0894ba46df1b0e53bb94e57d6110e4fb8e680240adabe48eb3428eec746fae8ed82e286f2131ebb57d93ad5422
def qTape : Nat := 0x1e84c5a6e190a4784f1eea88486193c87ab11ddfc7b421c40060011c0bc5c08183084ffa1b6e0735b16014520b1630067a31702863e71c1ec77b41d7446fc7185883be817c487bd118d887c711904c65ba1da1482cc1eec446fd22e84627f192a86f631e39866151d61c73ef16d5452bc1ae787900222506b2d1c6c0736c1bf0c70b922334700619ee86966170106ae51bc2c515620ee06682178746e9322e1c809218ff870901ae8c6e291a90c9a101b91066d3177704f1414edc66361568c6b4e154f0583d1c6bc64191f8e87a351794470b81932471e11aeac88081df8c5a741c0787f691a4786fa718e145d5e1b11072721eb1c5a491a640672f2016885f3214f87ebd1d570754d1ca1c71d91d4d057ef17f9475a01ee1c80da1924c7dfa1cc8c741919e5058fb1b8cc5be816b144da11a26c6b0b149405930177d46c9e14f986be21d3d870ba1cbc8713318ab43b0f1873082fc1a8ec816e1b9986ca81e9a0831820b684be72556467351c10c7ee61ee8864481f79c7be4158e056d2169a066351e42c5382184005a8819dd863da1f420602e1ab70702716a18709c19ea451d22324c653018a2c75d51d2306a2a1641866181ad745e0c17d3483be16fe859371e7bc5bfe18aec80e818f208a3b1b8b06ff72221c800b1f3dc76ac18510703f19a086d6c1a82482771bc88526e1cbe480fa1a858730618a7058321b58c73681e490600c19c7465741f11c895520cb480df1d39079941b3b86e04
def leftRow (r : Fin 2) (i : Dt × Qt) : Nat := readWord uTape 10 (120*r.val+24*i.1.val+i.2.val) % 1009
def vWeight (r : Fin 2) (d : Dt) (g : Gt) : Nat := readWord vTape 10 (50*r.val+10*d.val+g.val) % 1009
def target (r : Fin 2) (t : Ot) (k : Gt) : Nat := if 10*t.val+k.val = 90+r.val then 1 else 0
def quotient (r : Fin 2) (t : Ot) (k : Gt) : Nat := readWord qTape 18 (120*r.val+10*t.val+k.val)
abbrev Idx := Dt × (Qt ⊕ Gt)
def coordinate (i : Idx) : Et := Sum.elim (eta i.1) (pi i.1) i.2
def aNat (r : Fin 2) (t : Ot) (i : Idx) : Nat :=
  ((L i.1 (.inr t)).toNat * Sum.elim (fun q => leftRow r (i.1,q)) (vWeight r i.1) i.2) % 1009

theorem vCast : ∀ (r : Fin 2) d g, (vWeight r d g : ZMod 1009) =
    -(∑ q : Qt, (leftRow r (d,q) : ZMod 1009) * H (.inl d) (eta d q) g) := by decide +kernel
theorem aCast (r : Fin 2) (d : Dt) (t : Ot) (i : Qt ⊕ Gt) :
    (aNat r t (d,i) : ZMod 1009) =
      (L d (.inr t) : ZMod 1009) *
        Sum.elim (fun q => (leftRow r (d,q) : ZMod 1009)) (fun g => (vWeight r d g : ZMod 1009)) i := by
  have hl : ((L d (.inr t)).toNat : ZMod 1009) = (L d (.inr t) : ZMod 1009) := by
    simpa only [Int.cast_natCast] using
      congrArg (fun x : Int => (x : ZMod 1009)) (Int.toNat_of_nonneg (lPos _ _))
  cases i <;> simp only [aNat, ZMod.natCast_mod, Nat.cast_mul, hl, Sum.elim_inl, Sum.elim_inr]
theorem packedD0 (r : Fin 2) (b : Fin 6) :
    let t : Ot := ⟨0+b.val, by omega⟩
    (∑ i : Idx, aNat r t i * pack β (List.ofFn (Hnat (.inr t) (coordinate i)))) =
    pack β (List.ofFn (target r t)) + 1009 * pack β (List.ofFn (quotient r t)) := by
  fin_cases r
  all_goals fin_cases b
  all_goals decide +kernel

theorem folded_matches_target1522 (r : Fin 2) (b : Fin 6) (k : Gt) :
    let t : Ot := ⟨0+b.val, by omega⟩
    (∑ i : Idx, (aNat r t i : ZMod 1009) * H (.inr t) (coordinate i) k) =
      (target r t k : ZMod 1009) := by
  let t : Ot := ⟨0+b.val, by omega⟩
  have hh := zmod_product_row_of_exact_pack (B:=β) (p:=1009) (by decide)
    (aNat r t) (fun i => Hnat (.inr t) (coordinate i)) (target r t) (quotient r t)
  have hb (j : Gt) : (∑ i : Idx, aNat r t i * Hnat (.inr t) (coordinate i) j) < β := by
    calc
      _ ≤ ∑ _ : Idx, 1008*1008 := Finset.sum_le_sum fun i _ =>
        Nat.mul_le_mul (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))) (Hnat_bound _ _ _)
      _ = 170*(1008*1008) := by simp
      _ < β := by decide
  have htarget (j : Gt) : target r t j < 1009 := by unfold target; split <;> decide
  have hcarry (j : Gt) : target r t j + 1009*quotient r t j < β := by
    have hq : quotient r t j < 2^18 := Nat.mod_lt _ (by decide)
    change _ < 268435456
    unfold target
    split <;> omega
  have hp := hh hb htarget hcarry (packedD0 r b) k
  change (∑ i : Idx, (aNat r t i : ZMod 1009) * H (.inr t) (coordinate i) k) =
    (target r t k : ZMod 1009) at hp
  exact hp

#print axioms folded_matches_target1522
end
end N90T0
end RectangularH3.BandCoordinate.Mixed1522
