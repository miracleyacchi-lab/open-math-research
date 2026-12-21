import BandMixedFoldedData1522
import GaleDonorElimination1522
import PackedMatMul1312

namespace RectangularH3.BandCoordinate.Mixed1522
open Gale Matrix RectangularH3.Packet.G29Packed
open scoped BigOperators
namespace S88T9
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
abbrev β : Nat := 2^28
def uTape : Nat := 0x5b8b34bf53a4f23ac27edb5420495383e2cd7301f27ae86a274d9ec4210ba983de4e7e1c0f0dba5d7c6c3b3780c593ca87b30d76a545095464a4e396a8870a7470a4ab7d86c2b70addf4424c67d8cd4cd9d1cf14679c1b061cb0a96f63dc48d78f66531e59cf0e11672763ef234e03624e07725734502f904d90c8bb433592b823d6e7ed9a111f7cbb2f1b416e6552ee5f7401eb0dc5d6c1188de609847241d60a6dda08870bc9b186f0439d0cb84066fbb97c6451f730ca3de188e09ee08eece18893769f1da5d5cb2bf99b7d7a41657f85fa0becd8a2699f3a1967a56b7a8295c1852451630ec02afca937a7888fc73736e61960ca45d5ebe2f719f3ba3689ab3c0f818ba6e8d8a151c8977dfe165826d31564dd04dca2a9ef848f4c7c74cfa6fcd1b97b8824177a87c1d6
def vTape : Nat := 0x45a3ad0b38f9b9e5ac20373a0e975ba2b0e734bcdbf837a837f219d2b512f0a3c96be519c767f97def811b08ae92a000f89ea064d11d1caba3c9ac76112d273c3aafc268b31a21077ae1675e38b3f6ff7e541e51da2e18e552dca10d7485a73b4bf07db7bb8512f2bc416e648ca913f3d4ca3de72adac458cf133b30d8
def qTape : Nat := 0x1cb9454b319f5c702d1f104789618ba47a9f1cc2879461c96c63351ec7868761a75451a21de507644178e858081940c729416cc87983213b480f020e987dfd1de38420c18ab07af61b0b0815f1ab6c618b1eb0887801f9ec47c51f62c5efb17c9472381b4b056cd1b5f06d941422c52c616c0869581d1805d2d18c88632b1906866041d77c63c318f10723d1533873411c0ec5a7a2003c657119d8c78001e7e86abe163886606180b45b8f17d3086ce179545a391a60c50fa16e606dd31575c7742173f0638a1d7206f341cfa86d69137e45cec12c045e34195847e57199104db41d6b4839d1a49069b518bfc59221c5cc73d71e5045e5216b8060841e9f87f741e2e874a41ad5c70401899463fc1b818571e1847070a71cfb875801912876d01b2dc77a31e09c663f209446b9a1a7a850a91f10476881869065801a44c6f2518034723720ccc7dc420f1478321e934414419ae4820b1aefc81fe1bad86e4d1e1248b2820aa0498b239806cec199ac80151e36063ba1f4ac754217dd85ff114fbc65f61a6804c4916d5458a41590c642c1dd6856d01b5006e2517e986f381b66c5c152224c70231845c79cf1d3546cfa16a406c2d1a2a066cc193fc8e9d1996461731ce3463cb196cc7f8b16eb4854c1b3e8789222eac7c9e1cfa06c1113dbc6b121523463ca1749874971ade84aa71b59c7b0b19b446dd3164304bec1b4b46e8a1f8fc595217aec62db1e6d485e51d69878191ac6c6fd618d0c6a58
def leftRow (r : Fin 2) (i : Dt × Qt) : Nat := readWord uTape 10 (120*r.val+24*i.1.val+i.2.val) % 1009
def vWeight (r : Fin 2) (d : Dt) (g : Gt) : Nat := readWord vTape 10 (50*r.val+10*d.val+g.val) % 1009
def target (r : Fin 2) (t : Ot) (k : Gt) : Nat := if 10*t.val+k.val = 88+r.val then 1 else 0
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
theorem packedD0 (r : Fin 2) (b : Fin 3) :
    let t : Ot := ⟨9+b.val, by omega⟩
    (∑ i : Idx, aNat r t i * pack β (List.ofFn (Hnat (.inr t) (coordinate i)))) =
    pack β (List.ofFn (target r t)) + 1009 * pack β (List.ofFn (quotient r t)) := by
  fin_cases r
  all_goals fin_cases b
  all_goals decide +kernel

theorem folded_matches_target1522 (r : Fin 2) (b : Fin 3) (k : Gt) :
    let t : Ot := ⟨9+b.val, by omega⟩
    (∑ i : Idx, (aNat r t i : ZMod 1009) * H (.inr t) (coordinate i) k) =
      (target r t k : ZMod 1009) := by
  let t : Ot := ⟨9+b.val, by omega⟩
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
end S88T9
end RectangularH3.BandCoordinate.Mixed1522
