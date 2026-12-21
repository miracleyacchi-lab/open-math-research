import BandMixedFoldedData1522
import GaleDonorElimination1522
import PackedMatMul1312

namespace RectangularH3.BandCoordinate.Mixed1522
open Gale Matrix RectangularH3.Packet.G29Packed
open scoped BigOperators
namespace N78T0
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
abbrev β : Nat := 2^28
def uTape : Nat := 0x4686e8929740e1eeaba15192d1d879ea93fcaf5bbd4fe9f952c4431af0612182508baddced0b16c49024a09b99b5ed5d99f50b95b07371ba56827f7a401846fe072ea9fe3c5d4e444846a15316826ab2ca6d5d935b5283e10788949554081a338055e81c03a84d3b06dd4c3f6f630c9bcc959d0a58e5a0c18dcf70e533da6c91d37443c8ca03a5c0f3777e58b662c061d57a09f9d9f16f6b381faef216b6f87b3d899e492e2f51354f43060fed077bd60b4790975abc659776529fdd0ab80e761794abf4898f492f1ce9418fc28f55cb82602acdfe1f2a842a773f988bd74ad9a2fb81423f69df7c3b544a51730df65d2fb3b5f89a1292ff5ea970b1e2165a3906661d8a9806b2e190e1a642d2f6386ac0cf64eb3e4b626bb0351d22e620c849673f9677592899112b8dcc76
def vTape : Nat := 0xf4c54c8f531ae27f4f573185b2d8dad0b4639816033dd6126d7a418cdd667f4f10cfd55b6bb629793cb7e8dfee6b18bbb0a969dbab1f5e4311521be641365f5e4d0257f70660e06614afd150419db961a00d9698d104b9b2119d9bd4af26f30788666b29cd8450a623c8b223db95f1fa891e1ce16070b50370718ab660
def qTape : Nat := 0x1c734565f19000776d1d2a0750619d5083791bc187b0c1bcf05e061d2b8633c1a41051341b60871e91578459291685c6912145e874131d9dc73831ea68775c1b9703a8f181dc7e43199887fc7195b8644e1d7dc86a21dd604f0321d2c5e4e1688c6bfa18948529f1a8c46a2a144484f3b13e5c6a531d8f45d7a189a45b3f17f546b361f8b064401ecdc77af17de07c341e07c606d23f887d521baac80921e2f46e26163ac638518aa059c51805c89e118f185a8618dbc5eb216ed470f41729c7f871845067f21e35071921e2d8726715d3c61ec1465c5d8519af47ac019aac4b741ac407e8f1a96867d918a7055441a85068e71d840574f175ec5b911d78487741e62478401c6f87067180a06b481decc59b8198487a7c1f6dc7e89199f0820b1d3547d711f0ac728720a8470561c4b856e31d4cc794017c3867e91bc6c7a4618bd08665235bc8962213b0878e1e980493315ad068b9182cc6f7b16cb4583d1bc3479f31c21443771dbb05d3417fb066791a06c50821b9f063df144804aa011d20613818b904b8615ffc5552171a058b91cb3c52631a5a86bad173bc6f541b5845c7d21ca06748186c071121b6fc64be14a3c60531730c539216d3c8016155d455f41c7d85d7917b8c7383186f07c0319ebc6b721f590756e20e6c7893181806df116fe8680b197647cd51c00c4e3e1b6847b3017fcc6d4816f40472b19a306c191cd345a9716ff864fc1e27c7c261c84072481cba86bb8199fc63a4
def leftRow (r : Fin 2) (i : Dt × Qt) : Nat := readWord uTape 10 (120*r.val+24*i.1.val+i.2.val) % 1009
def vWeight (r : Fin 2) (d : Dt) (g : Gt) : Nat := readWord vTape 10 (50*r.val+10*d.val+g.val) % 1009
def target (r : Fin 2) (t : Ot) (k : Gt) : Nat := if 10*t.val+k.val = 78+r.val then 1 else 0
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
end N78T0
end RectangularH3.BandCoordinate.Mixed1522
