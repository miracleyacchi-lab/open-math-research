import BandMixedFoldedData1522
import GaleDonorElimination1522
import PackedMatMul1312

namespace RectangularH3.BandCoordinate.Mixed1522
open Gale Matrix RectangularH3.Packet.G29Packed
open scoped BigOperators
namespace N84T0
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
abbrev β : Nat := 2^28
def uTape : Nat := 0xd858b57f1958226bc9d16f8d55cc11f5d3b061bcd053c3751a570a39fe1c5b91441f540bd21760326e1fb93a233757b647bc13dde761f98be9509ee8562aab7a841b970664283802fab45e960bf65fd8ac314c5099818142f89f65a2f5dfe9d83a8f2a323f4ac8d0750b9e485818858e262e35f28db885e92e9c20af1f5a8b91e33c43df729386eae179be9301e6cc100de65bb2defce81e9f0e592f3b846791b311718253d84db9fba0dc65f8c2dc92ebd854a7dae18be001a751d14d15cf6b8a2d99e404099f4aed85a84c02d12c6599d81934139d53707e77c3c5e8a335b62b0566ac11924d5a038594ea544e86ac6b56599641819b8172af858f33094a2c92d40ec669906eacf5550e830527bc2a411f063e6a2b2057789a7ad3ecc114b9e4d014e8d6c62d893ab3090b
def vTape : Nat := 0xd6163a86b7e08bb58837e5d3eae8346a4c568c5983108cbc5503eda725529eb6b6c0e2dea09a26bb21e6e5ae638a0860a164a6980679f17d3d55e31d0f34dbf3c71e0c3d2a37e10065899021782c3df3043dffbded102e2dab806d5e8b8682ada8af219b836b9e86b195ace967ae148ccda713e71c2d0e977db7ec5c2b
def qTape : Nat := 0x1c290582517a646ca81ca946f63186407b5219e0473671b5b85fbf1aeb45d6f17c0c4d1e1b5586f50153c8582b184d463cf17a04723e1fc447e831d6ac75231b3683d621641c74ed19f187d0518b6460ac1e31483f81e38046ba213bc620118f7471131cc3c5fe21bd8c6c48149dc4b4017d8870221d0cc5868198186493182706c401f75c5c051a2246919165a86a1918dcc50721fc20686e172a070b2254b87f4e1a7907e5c1f7846c261cd1c9dfc1e234713d17ea45445146f46038150606af61882861b41d9186f411a60c6ce8139985d9f1534059b819218763318ad84f621aec876ea17aa463fc1767c4d4719c986e2c1e008570717bd867711faa885971e7147d2f1bcfc7698182686b4c1d6e4564418328750a1d8bc7b5d187fc7a6a1ca9477441b1685bbd1c940646119c984f601a59c6e3d164e853ca1696c5f8d13f8865c51c52870ed1e19c6bbc1a7503ef0190547ac11b1fc81351a158646c1df0887f31fc18484222444672f1a54075ee1c2b058e41c5407617153c855ae17b84683a1d7b057f9174a85ebe18c64633c1dd985e471ad6c701f1741c6fac1abd054f321de46cfb191286dd81f3087068165906f921a8dc6354183c88e3a195e466651e5745e9c19bec778318e28890e1c02c76872311c7ba61baec6d4116a64659a1817c66f518f287c2a1ac1c53bf1c1a473cd17d1c634817fb0471519c3461f91bf2c4f4818ab065df20ae47c782053076711a84c789a19ddc6b61
def leftRow (r : Fin 2) (i : Dt × Qt) : Nat := readWord uTape 10 (120*r.val+24*i.1.val+i.2.val) % 1009
def vWeight (r : Fin 2) (d : Dt) (g : Gt) : Nat := readWord vTape 10 (50*r.val+10*d.val+g.val) % 1009
def target (r : Fin 2) (t : Ot) (k : Gt) : Nat := if 10*t.val+k.val = 84+r.val then 1 else 0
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
end N84T0
end RectangularH3.BandCoordinate.Mixed1522
