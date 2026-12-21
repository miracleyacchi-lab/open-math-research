import BandMixedFoldedData1522
import GaleDonorElimination1522
import PackedMatMul1312

namespace RectangularH3.BandCoordinate.Mixed1522
open Gale Matrix RectangularH3.Packet.G29Packed
open scoped BigOperators
namespace N100T0
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
abbrev β : Nat := 2^28
def uTape : Nat := 0x7c03875208aa2a6b8affbdbb05062da8cdc5a984a40bdfbf875c55134a4e8b9bafb72a8726eca32d8ca6f9aa6c444ef2c6bc8103b805efcc5ca9a18607b9fdc5fe27a6fd5aa2a6627b75dabb595570a53cef566244eff35e7c50f3fd04ef93d3c254c89e962421156c7944c9340e28a0e35b809ee2407b3e8758ed32b3f3392940cf1448b22058bc5b36e6f595f581b1808709239a0e7e096c4d37b575b3f58ad34dcc44ce8def80d587f169985894c54abb6da15da3eab73db91cb3cd4714494a4b2c6c6b1ae48f266ed4bfedf80882d1a8b6fc58117b3bebd723d83de959ea412828f88071446ac3f2b9872928926e9e9a110d6ef2f0a3ba1f14d9fe1afbdcde867fcf17e1993902b734f30bd3626cded8334a5008a7b79aad708912b68d0f599c87015caacdc8b3c8d9bc
def vTape : Nat := 0x2959d9b9c9c366bec54607aea5ec57faab66bd9e770b4d6fc2ccd40acc93f12d8713edaefedf86ec180d826d114613e915853212a250541d8f559c9c615f86d62554e8d00e4188d8ae61bee9c6c5ffe8c9414c314f39dd0398b8227883bc139b197a3ee40caef30e54c856f628186c8482463df338fd14d325a9ac2bd0
def qTape : Nat := 0x1caa05d3317ab46c5f1d66474c1189e47fa11abb87c871d6b863441f6fc677b1ab7c51381e140785417f245f001433c5a581535467cd1b8306e8d1c8e46e9e18f503a3216f9c7b7d1b4008233178a463961e3087f971e6b84f4421ab066d31b5406f901d9145dd71d35071d8154784fe7170547e9b20af05ef41ae0065f01c8a86c8122a946bbf1ba48770415bbc704e1b5b8538720bb06ed319198755b1ff2473fe16ed86f1f1c2bc6b5b1aa388e691bf1464ef1a0e45e0616df074af14b747eaf178a46d691d7dc70421c9a06e19171906351176d465d11a54c80521cff4531c1ddec85c8194e86fb318c9849a61b5e871d01e708560514f5457f01adc877a419ea46b3b19cc86d3b163a4621c1d59c572d17afc73d51da0c78f8197087cb91c7d47fa61c590635a1ccfc60a71800c4d131b9f86e6c14bec5d0e184d46b6117028678b1f1607a2a1f07870681bbc03e3917be472eb19a4c7e4d176f4614f1e1c083f71efa8499724b8467971ade0733e1bd805b261ba247ad216bb458b116ed876601ff305bf619cec5f061a49066861f67865201c7c475701885079681ca505f5923f7477171b55881202227483131954c77001ebdc6e121afc49f351dbdc6bcb1cb845d6318d187375164d47e9f19eb066dc2128878b220e34722b165ec684e161d0704e192e882c51cacc4f141dc7486271a76c725e18eac4e051c4a8766f1f0805df41b3746acb2244490cc21b7089601da7082a81af287a4c
def leftRow (r : Fin 2) (i : Dt × Qt) : Nat := readWord uTape 10 (120*r.val+24*i.1.val+i.2.val) % 1009
def vWeight (r : Fin 2) (d : Dt) (g : Gt) : Nat := readWord vTape 10 (50*r.val+10*d.val+g.val) % 1009
def target (r : Fin 2) (t : Ot) (k : Gt) : Nat := if 10*t.val+k.val = 100+r.val then 1 else 0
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
end N100T0
end RectangularH3.BandCoordinate.Mixed1522
