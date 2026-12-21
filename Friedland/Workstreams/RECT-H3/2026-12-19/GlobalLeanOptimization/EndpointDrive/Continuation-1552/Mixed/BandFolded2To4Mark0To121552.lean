import BandMixedFoldedData1522
import GaleDonorElimination1522
import PackedMatMul1312

namespace RectangularH3.BandCoordinate.Mixed1522
open Gale Matrix RectangularH3.Packet.G29Packed
open scoped BigOperators
namespace R2T0
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
abbrev β : Nat := 2^28
def uTape : Nat := 0x11706fa5c9f896e137ce75941ae20d9c1869f0a6485940922973124a7278c10b9dc6dd9afac4e63058a44d643f2fd97108b9f80f9e9c4312270f88f81e7e0b7e9b8b4de0f8f63630bdbd0c2d68a042127c6b2312c7ba36b51361b878f05100546ac6b38829d70ec75b95162f606a1f87470782c17afd8dbc7987d531f63b8bee744373c3fe573545855cd81fc8d2e32d32cee454cda6a47da51d6d83402a626fcf6200ffd71b4f02b1d4d349f0cecb6a539570f7255c3a357b4b16c511c67f6ed76dbc933705f63e12352c2b5d780532b601c5974a25f7a2ea0b68b3c12945755aecfd8f2c5cb7370189e3584232fdb9dca1872c95b94ac86e98bf4a45a8b33456e5d88a411808226f419159044462e2af7579d87e96d046715959fbbec3be89bcd7969b4a21b771c21927b0
def vTape : Nat := 0xa5815d1de565357dcf8fcf2fcc0c4df8cf2520f16bdba7f027c66e2182037f74380ddc1acc8c34bb045724b6c0b13d67627787834248485aa0fefacabeaf114c94cb2fe36201c43d27e84d7520dc3937316811c883d49a30d679b20941ad300eda900ee87c777ddc66684fda6ae53c846504d5553932fc342270faffb7
def qTape : Nat := 0x1eb745e601934878251f2287f9b19b3481741d5d47c9819c0858c81c948603d18c1051041a4c4730f166b85c1517b2872d1157ec79df20e04823b1ec487b7c1d8f0435517ce077bb1aa6875cf182ec5fb51d5707f8b1e98847e422de46b86192c8735f1c72060551f808737315b584f23157e46c5a1dc405e2318884640e1917464381dca05fcb187c066ce14eb06d1a1b904524a1fe30635b17dd0712f20a806c8a16a9072b91abf8645c199288ee419694636d1bdc85ba116ea873061745c789b18cd064691e62c7571203ec81d81839c7612193fc6fa31d06c8b4e1f1ac55cf203a88d2d1a6087a491a974513b1e49c7a0620b0c602f1a4ac6c9521c3c8e6420ef87d701e06c7ab01b27c70d81c9fc5926186dc77731d27c7c84196407b761bd04768018bd856c11ad9c61a417cbc4a7b1aae067df14bf44f35198bc681b1797072a51ee4c73cb1f250739d1cb2c402b176747fff1ac507fdd18f5063782007c88e21e8d850c126a5471d71cf80807f1e64464601f2088302180585b0614c48680a1aab05132177ec56ad16fa85eda1b73c580117cb46bd9151d466ec19bbc50801f2706554173506ca51de746aff1642865fe18b105bf117c5c8557181705c04190f852301680c649d14bd8708a1859459c71e87467f12012c777717bc0704e1842c6d421b9248d9b20100525b1f2488d2a1cadc7ca71aa94530a1de18761521d8463f816ba45a7c1dbf47f9e1e35470e81bf246ce31991069b4
def leftRow (r : Fin 2) (i : Dt × Qt) : Nat := readWord uTape 10 (120*r.val+24*i.1.val+i.2.val) % 1009
def vWeight (r : Fin 2) (d : Dt) (g : Gt) : Nat := readWord vTape 10 (50*r.val+10*d.val+g.val) % 1009
def target (r : Fin 2) (t : Ot) (k : Gt) : Nat := if 10*t.val+k.val = 2+r.val then 1 else 0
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
theorem packedD0 (r : Fin 2) (b : Fin 12) :
    let t : Ot := ⟨0+b.val, by omega⟩
    (∑ i : Idx, aNat r t i * pack β (List.ofFn (Hnat (.inr t) (coordinate i)))) =
    pack β (List.ofFn (target r t)) + 1009 * pack β (List.ofFn (quotient r t)) := by
  fin_cases r <;> fin_cases b <;> decide +kernel

theorem folded_matches_target1522 (r : Fin 2) (b : Fin 12) (k : Gt) :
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
end R2T0
end RectangularH3.BandCoordinate.Mixed1522
