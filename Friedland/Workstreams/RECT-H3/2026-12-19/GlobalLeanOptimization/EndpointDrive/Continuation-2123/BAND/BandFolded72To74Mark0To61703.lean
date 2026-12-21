import BandMixedFoldedData1522
import GaleDonorElimination1522
import PackedMatMul1312

namespace RectangularH3.BandCoordinate.Mixed1522
open Gale Matrix RectangularH3.Packet.G29Packed
open scoped BigOperators
namespace N72T0
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
abbrev β : Nat := 2^28
def uTape : Nat := 0x762ea05e8d9dc7e5485c52339176fba8816f75272ba87c6be176c0ce1a1c06371286b822c1114970dcbc6a1ee415f7e2a86e2afc6570c9a1924595e931784f1e3b388c0b31d93b1f4f3bac2516607e1e4913d5b0557ded3e3240ebe8768779e9e8755263eb8116fbd64d8b9382a2fb11e71e5c6ad52702e0fbe7ef1813be78779dddfc31ccca6203866b2038ad72e2d3ad5d0b7cbf1e72c9722fefa8aeccf49fd9256bb806ecd2f76fcdcbb506e523d172229e064bb109429cc9edf761ed77f02d00e5316ca13323f3d0eb405bf679c4625d4ac2de5754e013160d694b1e69f93bf81713838cc48918b78ae990b4e895f682572d3a19e68c983e8847eaa1bad6aa68ea41f5b4fc94c65ffe940c7566750a17c964ec73f03eb6f10c97806e1841276c456fef494d911de6b621
def vTape : Nat := 0x527cc1d6f03086f38a0ab1953e315b40bc185d9501ef775f30bd4bde8b29b3febf00d707cf18359dbceec3a2751264594cd82492fa94708e955a7372fa605dbaaf4c1e963d25ef44bcdce0fb455c6d3b3a637dd4459307fa2a396852ba98219c9380f51cbf50b23ba73532644e33a1e43571a27cd69658da13f0f7f81c
def qTape : Nat := 0x19444487715fb863711add06a5b15214678819d946b4e1c77860da1f6a46a571b64c58cc1efac84d118d4c630118b60697f18cb4783120b987c5d1f3187a871c21840bb189bc7abe1afa87f5e19d3462da1ce2c85601eee8496a23884684319f3079751db5062301f70877fc17b48592f17164693a1cf345cf5195a85a9c193c45d121ec505d6518094695315f0c6a47190f053ac1f39060bd173ac7070241787fae188ac6c311d1486a601c24093f21d448616d1e3084eb217f1c7601192f87eb5194bc72351fe9076341c9e8765a164a8697516a0064d51a95c7d8b1dfc44dd91cf207dbe18cd86a621819047591946869131c1905743184845d851cac884c11ccb8786c1b2346f99193c861311c54c57fb16e7c73431df5873c118b607f281bdfc78181bdcc5df91ae445adf186004ec71bae0790515180527319c746929174f072a91fefc768e1f7bc767f1af543dc218ac076961a5f07c8f1a258647e1c3f87d511e700497a22f90632f18784705419f3057af1a28c6e8814d68526c15e00698d1bcd8513b16e805e81172dc63051defc5a1b1ace0771a17a5878121c30c5a0121428719a1a0207a032267c7cf81970c78071c04871031b0789ffb1c0106f9a1c57462271889c76de1a0f885961b6087669217d07c681d2046e441633862ea146b461b11a40c86111bc644cdc1c1647e9c197c46aae185c052e91b16472be1fe9451541748c60ad21588867b202247a411cde879bf189807124
def leftRow (r : Fin 2) (i : Dt × Qt) : Nat := readWord uTape 10 (120*r.val+24*i.1.val+i.2.val) % 1009
def vWeight (r : Fin 2) (d : Dt) (g : Gt) : Nat := readWord vTape 10 (50*r.val+10*d.val+g.val) % 1009
def target (r : Fin 2) (t : Ot) (k : Gt) : Nat := if 10*t.val+k.val = 72+r.val then 1 else 0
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
end N72T0
end RectangularH3.BandCoordinate.Mixed1522
