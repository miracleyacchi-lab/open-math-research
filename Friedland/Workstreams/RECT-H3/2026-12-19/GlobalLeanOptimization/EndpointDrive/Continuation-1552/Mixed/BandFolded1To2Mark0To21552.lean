import BandMixedFoldedData1522
import GaleDonorElimination1522
import PackedMatMul1312

namespace RectangularH3.BandCoordinate.Mixed1522
open Gale Matrix RectangularH3.Packet.G29Packed
open scoped BigOperators
namespace R1T0
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
abbrev β : Nat := 2^28
def uTape : Nat := 0x6d5de2d5775c37ab5eb447aa891dc472be39cf4f22334f654d5ccd73e997c6465d02dcc63c5cb7456e95b2a49a7d4b8812ed2c199b58db8edfc82969189e8d572b7fd108c2fdb8f5d08dffb21d8ea2e01df32f30c0d0452b1562b19dbb7c3143513559a7b97e1dc94ee9f9addc84b8dfdf6538dcd0fe36fbed955b83b4f20738e7a37c5849ba5788d87d3893c5e3f8b23764267a2c0a
def vTape : Nat := 0x5cdbdadf52ed546d2ccaa3c9479c10626aaaa24ddc5a1191929a4de13b781794f51e004e6264ca1463d5bec8b995f53228ee80a29b73a29bdbfdbe06132e4
def qTape : Nat := 0x1b33460bb16b1c6f1c1b80c6fd41a55c79ef1c024752419fec59f41d60c65451a8f455ef1b51c73511648c5c7818210694b1598872ac1f6f07e751cf90763f1b9143f45198887ce01abfc887b1a59867b31fab08654204404d841fd385f75170fc6d881967053e61a8506823139085068170686bc11ce785a97177a06310193106b1e1f8505e591afd46e7e17b646e861caec55cf2237069a11903073b6226bc7d7e1845c75711c5c86ea11bbe09f121d10c69fa1dfc05e3b1a12470c1183e87eba1ab2074e7223687cbb1fa9874bd17b7c6a84176906e0a1a3e486961d02c52e71834c6e20164445cf51624045ea18640639e194ec4f9c18f2467641f1b085791d8587c9d1cee47339190506d74
def leftRow (r : Fin 1) (i : Dt × Qt) : Nat := readWord uTape 10 (120*r.val+24*i.1.val+i.2.val) % 1009
def vWeight (r : Fin 1) (d : Dt) (g : Gt) : Nat := readWord vTape 10 (50*r.val+10*d.val+g.val) % 1009
def target (r : Fin 1) (t : Ot) (k : Gt) : Nat := if 10*t.val+k.val = 1+r.val then 1 else 0
def quotient (r : Fin 1) (t : Ot) (k : Gt) : Nat := readWord qTape 18 (120*r.val+10*t.val+k.val)
abbrev Idx := Dt × (Qt ⊕ Gt)
def coordinate (i : Idx) : Et := Sum.elim (eta i.1) (pi i.1) i.2
def aNat (r : Fin 1) (t : Ot) (i : Idx) : Nat :=
  ((L i.1 (.inr t)).toNat * Sum.elim (fun q => leftRow r (i.1,q)) (vWeight r i.1) i.2) % 1009

theorem vCast : ∀ (r : Fin 1) d g, (vWeight r d g : ZMod 1009) =
    -(∑ q : Qt, (leftRow r (d,q) : ZMod 1009) * H (.inl d) (eta d q) g) := by decide +kernel
theorem aCast (r : Fin 1) (d : Dt) (t : Ot) (i : Qt ⊕ Gt) :
    (aNat r t (d,i) : ZMod 1009) =
      (L d (.inr t) : ZMod 1009) *
        Sum.elim (fun q => (leftRow r (d,q) : ZMod 1009)) (fun g => (vWeight r d g : ZMod 1009)) i := by
  have hl : ((L d (.inr t)).toNat : ZMod 1009) = (L d (.inr t) : ZMod 1009) := by
    simpa only [Int.cast_natCast] using
      congrArg (fun x : Int => (x : ZMod 1009)) (Int.toNat_of_nonneg (lPos _ _))
  cases i <;> simp only [aNat, ZMod.natCast_mod, Nat.cast_mul, hl, Sum.elim_inl, Sum.elim_inr]
theorem packedD0 : ∀ (r : Fin 1) (b : Fin 2),
    let t : Ot := ⟨0+b.val, by omega⟩
    (∑ i : Idx, aNat r t i * pack β (List.ofFn (Hnat (.inr t) (coordinate i)))) =
    pack β (List.ofFn (target r t)) + 1009 * pack β (List.ofFn (quotient r t)) := by
  decide +kernel

theorem folded_matches_target1522 (r : Fin 1) (b : Fin 2) (k : Gt) :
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
end R1T0
end RectangularH3.BandCoordinate.Mixed1522
