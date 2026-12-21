import BandMixedFoldedData1522
import GaleDonorElimination1522
import PackedMatMul1312

namespace RectangularH3.BandCoordinate.Mixed1522
open Gale Matrix RectangularH3.Packet.G29Packed
open scoped BigOperators
namespace N82T6
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
abbrev β : Nat := 2^28
def uTape : Nat := 0x54d466919c66e85b39286b18bb25d71633ef7a953283b86eb2964282bfddf689e583ecbf0511cadd2f62cc954da8fa9ba0e3393e64313ae811136b647644f3fad687d3fa460d8a2f8a114863c8340f1715cbc82e50ce3cee427a821fe950d4c736d3e2597804e40f9ff5c6f18e990e2167fe1f63a2f8854ee2cac8e966b20ef1f2c3ec96c9a990c1e289cab3731d215cb4a0068494cb9958cc9ecf712a0d8df5668c4efd80f8f7d5aaf91374c0ef916b397855ff09947f5a02f8639920537a1a1f79b767188e0e7056d76935d06969f7ee75f2dc2e71712b4f9aed3edb4520f3cacd741cc9f4611ae5848f3309046e76bb122227095aa877a2476674d11a025ad6ac568f04db41c73ac74f7224bd469a597058e2f51e94b45deb8a22018aad77933b5391f3bcfaa93d425309
def vTape : Nat := 0x132d3b0a56f1027002f0d9c1809946c22e8701c45278b54fd36d4b7bf6da691dc828bd317463b6e5f2216fa71e3e3db6c40399111ea4ad869c44f0e4909eb8ecfeb8dd45d5d3285cbeefde98e3cee8d60f76f5b1f1cf5898c3327a4c1ba1a3f3e708178fbeec1f0aa8f7a06d245b7f6508723edf2da41f2e92c42e57b2
def qTape : Nat := 0x1d51c4ec618fd878d8205287af21693079921abe86fa51d0a865681d338651f18ec44d011c19073571776c5ff81638c5dec1583064f21c3146d8c1da306b6d19b6c3cfc1bbac82141c4c8879b1cc5c653f217a4925922c7c4e9023d546d781da887c581df7c622d1e1487963172e45a82167246a311e0e45bc31aab460ee17d2466382065c61341d00074dd1808874cd1a5bc590921cfc7131196b07ae21e46869cd165a868f719ec45cc6195a087de184185b111c40856ae1841473d816c187a06195e06a8220abc74be1ca30660613bec613213ab45ff6179d4802519cf4449a1ac7c740e16de8643c1642044b117a2866cc1ad084c461741c5e1b1e890886f1fba47b321c28076161acec69101cd18504f1993073461f6b873571857878ad1c81879811b5bc5f8a1d460657f1a93c52f51b238757f16c90598e16c14618b14e8466571ad186cd81c6bc6e7919f743879182d075cd1a1e07f7319fac62da1c3407fb61dde0475a215a4654217b7c6f841b3c85abb1b82c7160144dc4e3c154dc6ab21d110595a1778455f5177e463491d4ec5f91189fc71ca14d546b5c19cb84ea91f52863f317c5c6b971e640738016808679c1b2f865a2184748a81190dc5bd81ad3c575017d7477c3189b085d21a82076c120f987be01f58c7705177e0685c165c065721a97884e21cc604d9b1ab847ad519c54645a173384fbe1ae946a921effc55b617fa85bb11e34c7a3d1c8b46fbb1ba707055187746531
def leftRow (r : Fin 2) (i : Dt × Qt) : Nat := readWord uTape 10 (120*r.val+24*i.1.val+i.2.val) % 1009
def vWeight (r : Fin 2) (d : Dt) (g : Gt) : Nat := readWord vTape 10 (50*r.val+10*d.val+g.val) % 1009
def target (r : Fin 2) (t : Ot) (k : Gt) : Nat := if 10*t.val+k.val = 82+r.val then 1 else 0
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
end N82T6
end RectangularH3.BandCoordinate.Mixed1522
