import BandMixedFoldedData1522
import GaleDonorElimination1522
import PackedMatMul1312

namespace RectangularH3.BandCoordinate.Mixed1522
open Gale Matrix RectangularH3.Packet.G29Packed
open scoped BigOperators
namespace N94T0
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
abbrev β : Nat := 2^28
def uTape : Nat := 0x3c3810514ceb0c13074474b517c5ff4342dc3cd58002cddddcf11de3828049dd706fa11122f59af6a676b65f52a6412c53af6a50d91421dc546ed32b2c37ba2e3e3de629295e3c6718b6f8477058caaaa7a1b16490ed911334e4b0b3748f3675fb57cdf14ead9657bdcf274e609d5c2b3ee6fa91bda35d2e154db2d47545479f199b247d86e50969b4fce22edbf29179e8de6a60d7e5e63d81adfda313cf0d5bc108c07ee8707e396287454ac1b5df1a1707c4ec7a89d682a9c1a2301629b80ef45ca04836a6274d0cfe36c022c392b4f7d5cad74b0bb89cde6b73db5d67af7660059b3428ab1a139b3bd08c33e2a3a4c1b35b983f16d48bc6c75e635f38af25981ade19ac9fc3ba1763257d6d361c55d06d93f5e71068569869cd1aa7f0ca8ee20bba77e50580847ddc8b4d
def vTape : Nat := 0xa9d1b53164e17ed2cd1366308832f8f3de83d3140b0138b52fce5dff3f3406210df14ab3bb1945df13a26d9d445fc783fe32bd2ef14110b7e1c40ccfcca3fa441f46d2dfb7ed168ff21c120ec9a69b817475fea8140086170a6d8afb4f0d8505f06c5c912b04fe0a0201c8fb783901debcd7d395470fb101f061f09f7d
def qTape : Nat := 0x1e7ec60f0180d06faa1f14482c019bc4806b1ccb08aea19a345b9619cdc5f531785c48961b0c064e114e085719193d8690618adc7a2a1f1a8779b1d74c7d251abe43ceb14e7c6f6017f5474d8170745e511aa5c78e71b6b0454d21bcc65a619c3470ea1b39054821c3ec6e12152804e4313f7863ea1ad94557c17f98502916c0464491cfb05dd21b3a07a1816c4c78201c6a85b5e22f6c6b5519de07e9a1d73c7350171a0648a19af0630817d58858d181385acc1b56c531715be4748917060743d18a606ce51dc5c71ed1ee1074ea1761c69201748064f81b82c811b1c68052c11e3bc84e81a848712719f0453411b59872d01f90c588c1845062951c6807f9c1e1dc7992190dc73f018f3866f41c9b0556e185cc727a1f2fc79c2184ec76b41cc1473de1c2b861bb1e2a868f71a75454fa1c330736316ad060f51a884796d19bb881ea22b288fc822dd8880e208f449be17e047d8218b187fac19cbc64c81f9a889171fab44e5c203705ea8189ec6f301bcbc59601b6b4688c151c44e42163c46cd21d11c5b3f180946043185a866211ef985dc21cc9c75bc18bfc767a1d3985da6233bc70c9192947805234f87f24191446fbc1c388648d1b4789cf21aa7465321cf005a63185787e101ab4c85b71b44c771521aa4790b20750772a189c86a03171006b6d1a664886a1caec519d1d29483991a1f86d6c18d3055391b16870e61f17c5e6818a8864b81fe808fd11f610808a1c9a0792e18aac6c4b
def leftRow (r : Fin 2) (i : Dt × Qt) : Nat := readWord uTape 10 (120*r.val+24*i.1.val+i.2.val) % 1009
def vWeight (r : Fin 2) (d : Dt) (g : Gt) : Nat := readWord vTape 10 (50*r.val+10*d.val+g.val) % 1009
def target (r : Fin 2) (t : Ot) (k : Gt) : Nat := if 10*t.val+k.val = 94+r.val then 1 else 0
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
end N94T0
end RectangularH3.BandCoordinate.Mixed1522
