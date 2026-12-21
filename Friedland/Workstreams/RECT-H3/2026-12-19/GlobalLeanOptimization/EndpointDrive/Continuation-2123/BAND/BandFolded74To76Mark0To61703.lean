import BandMixedFoldedData1522
import GaleDonorElimination1522
import PackedMatMul1312

namespace RectangularH3.BandCoordinate.Mixed1522
open Gale Matrix RectangularH3.Packet.G29Packed
open scoped BigOperators
namespace N74T0
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
abbrev β : Nat := 2^28
def uTape : Nat := 0xfbc4a87b83ee2ef673eae99af1f4c08864f6440e881ebc9f977b2a782760d6d7e43e67f114fd9bc2b565a10999c90c98b78113db740bad44f881cb6088b45cf2e917ea6d2da095731ec2b3b15e337a14ab4438931631a1850a1f53879f16460a7d5707bcd6da351a602372600c5124c165b7c0b6f1420b117edba9460d11762d85d90e90724b644765ebe9c65bc03af4c27ef049ef7d65b7346b21dde33ce1cae9a161fe0f11f509bea24a1d598d69e95231d25b1e8579731f0f5c9a4fa8b09d2edabca6c337eac182eaed848956297ca5e42a05a530f0e723ff7a0fdd0e1084a012d6f3349140b2a20079ab117c710cf21b7550acf424ac670808400a1d7631092e7f675169ebafc1e447a3a546d40d81b8920a69dc1af8f7c536f7e796861d7ebb02f5ce2da20c36b64d42
def vTape : Nat := 0xed621b1a81e31147586a764a45cdb9597cb85ad009edc78eb121fdbba54a57a2968ab96113b284799b7c9985a23f102981ea905b4799506e81e0f8b8de0465d8eaa8e79396c9d573b87b39eae8962ea3d9465e03d3dc69b56f6ccda8373e3c6a6691b9e0a4c56a507fed472889c0de1a2946ac3d3ea4aa116baa5b49ad
def qTape : Nat := 0x1db345bec1872075671d6ac7b2b17f3c7a501c36477891b5ec5bc11c8485e77185744ee81cf2072d7171a45d3e18d746aa715f5871521f06c7c5f1d73872a21bfa83d861931480d31be9483da19ab865611f52c89e41feb04fa420e90654a1a1a877141d8a0630e1eee06e29166345611180f07938206cc60b81aabc65851aaa4728f21c006c761dc9073dc193e476ae1cab45c36225c473c919dcc7ffb2040878cf1884875271d5d0667c19af0952d1a90c62231e3c462a31aec4807118eb48b3a1d004724624d40847220ee47adf18a506b97170486f2a1cef486521e03857731c55480e31774c668c17b6847761bf4474501c93c5b87177205f1f1e26084071d5b8794b1ac0874491752866b61cff0655518aa875571efbc781a195a87eaa1cfd07bc31c7a063c81def069cb19da44d311c1f474501895467ed162cc65311534c6cea1d47c765f1bb08720a19e9836f218138744b1a86c7b4819e1065af1ddf080c21e8ec490d239a8700a1a1107ac41f364672e1eec47afa18ab05ff61633c6fb21cdc0582917c305d63161ac6a7c1e3b45dcf1b8d07ee1196207b821c2bc5b5924ed077d21d0947f971f28073e8170bc65b41952060e2193308ff3198485c641aecc559517380791d162d879c6168b4683f1da906eb71f2087d1a16f1474201784c72cc1996081421dc7050c81e548878a1acfc77fc1a40452521be84759e1fdc85b0c169f866791f06882af1f4dc7e1e1a98473bb1836466c3
def leftRow (r : Fin 2) (i : Dt × Qt) : Nat := readWord uTape 10 (120*r.val+24*i.1.val+i.2.val) % 1009
def vWeight (r : Fin 2) (d : Dt) (g : Gt) : Nat := readWord vTape 10 (50*r.val+10*d.val+g.val) % 1009
def target (r : Fin 2) (t : Ot) (k : Gt) : Nat := if 10*t.val+k.val = 74+r.val then 1 else 0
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
end N74T0
end RectangularH3.BandCoordinate.Mixed1522
