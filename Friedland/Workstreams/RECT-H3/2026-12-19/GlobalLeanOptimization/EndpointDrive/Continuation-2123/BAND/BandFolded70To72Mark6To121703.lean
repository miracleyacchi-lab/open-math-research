import BandMixedFoldedData1522
import GaleDonorElimination1522
import PackedMatMul1312

namespace RectangularH3.BandCoordinate.Mixed1522
open Gale Matrix RectangularH3.Packet.G29Packed
open scoped BigOperators
namespace N70T6
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
abbrev β : Nat := 2^28
def uTape : Nat := 0x95be1a7e4d4a92ab08bd69c29a386a614af869908c1f6a4a3a6ef0bac4fdf88cec109c8272c23bb9e9f1da7e52a354a55063f4c3576eabc29e6cb322467cdc863fc2012dc2821f6cb84010ec27af95a1663300770229321da2c891b9daa074d9eab9911f54a6bbe93b54711d98ca6666c90923d48d6869b97ad600f5de5b1fbe4e38921a5c2b1c51c474b860e64ad2fabbb76a14d047e9694d9d1a8b210ea96785ad639f01b9be14d17dce8c3d68a8deba373a2f10e152a31196c6aa7a35e4a73dadd97886195a8dd7c35cab9ed075a57c94d2de7df28becc1f4f4e62edea522f69755b6e5f4f156685601c4b338cbe67bc2e75391f72dbe19dbf3a552249abd747c9de74da8e3731d9ebf0da5bb03c6e39311f5468c8ba3185e482ae591c9e6051af9c7660b08bf451652c4
def vTape : Nat := 0x4d7598637010ccbbc32ac8d8249fa2631e8efb3c9e0e64db5a5740dd92bc43eeb60ea403a712d10125c51f61c6d38b24c31f69db5846f0c7c896d8c1a32261027510133213cbcdd8e741d39fdf7eec5187455564639ae4fa193b7f78b062974aadc7e171f75e37d6f6e9d27aada150179871e9e6f7a3dd606d40b3da49
def qTape : Nat := 0x1bc28537817360781c1bf446fc117e74771e19e3c6c971b1505f1a1ccec60f718aa0506d1b12870de163d45841198a467791558472d71fc707b9e1e70c6f4d1bbc84293164046e06179f477c81753458551be387c1b1dd703eb824c646b991b03c78ad1eb6860701e31c79bf19060636416818708d1e8405d091957064001a22468f81f5b060361b7c872f7163646cfd19b54502f204e86a541811c711c1eb2c7444160f873ec1bb04643216ab887ed190845ee31dcec5c191923c76f0192207eaf1b9fc6bfd21d0081b820f1c7a0b16a786ae515e3c63f71c2ec85bd1cff44ed81f27c88dd1a0706d091a37450ec1da007748203e05f1e17f845d871eb1c7f501f04874761c19477f819adc6b731e5cc5feb180fc730e1d8587ffb194e082131ba9c7f571d95867741d77067831a85451561ccf075b3175c45e64199946da1180b473791f1387c57203787bb21c98c4216178a07464191b87b7f181945c3e1e1fc841c1e464451222bbc5fe517f8873df1bc185e441ce5c75bc15bac5329178bc713f1f15463461b65063e31ba106a2c21ee467ea1dd507a5619ec8781c1d4645ee82574c732b195e07ea71d5886ab514e9472c91b6485e97175448a9218e805c461bf3c64891935876fd17978825e1b2f874c8232947cae1d3c872621542c69c01676c670e194747ea11c9cc4a231aae87198172e05a8914db841c51863460df1a9104cbe1778065481d7108a2c2071886ad1adac80ed19a8c68bc
def leftRow (r : Fin 2) (i : Dt × Qt) : Nat := readWord uTape 10 (120*r.val+24*i.1.val+i.2.val) % 1009
def vWeight (r : Fin 2) (d : Dt) (g : Gt) : Nat := readWord vTape 10 (50*r.val+10*d.val+g.val) % 1009
def target (r : Fin 2) (t : Ot) (k : Gt) : Nat := if 10*t.val+k.val = 70+r.val then 1 else 0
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
    let t : Ot := ⟨6+b.val, by omega⟩
    (∑ i : Idx, aNat r t i * pack β (List.ofFn (Hnat (.inr t) (coordinate i)))) =
    pack β (List.ofFn (target r t)) + 1009 * pack β (List.ofFn (quotient r t)) := by
  fin_cases r
  all_goals fin_cases b
  all_goals decide +kernel

theorem folded_matches_target1522 (r : Fin 2) (b : Fin 6) (k : Gt) :
    let t : Ot := ⟨6+b.val, by omega⟩
    (∑ i : Idx, (aNat r t i : ZMod 1009) * H (.inr t) (coordinate i) k) =
      (target r t k : ZMod 1009) := by
  let t : Ot := ⟨6+b.val, by omega⟩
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
end N70T6
end RectangularH3.BandCoordinate.Mixed1522
