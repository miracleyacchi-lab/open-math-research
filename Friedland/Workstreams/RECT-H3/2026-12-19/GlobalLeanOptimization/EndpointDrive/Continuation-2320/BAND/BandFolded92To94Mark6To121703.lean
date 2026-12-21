import BandMixedFoldedData1522
import GaleDonorElimination1522
import PackedMatMul1312

namespace RectangularH3.BandCoordinate.Mixed1522
open Gale Matrix RectangularH3.Packet.G29Packed
open scoped BigOperators
namespace N92T6
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
abbrev β : Nat := 2^28
def uTape : Nat := 0x2b71c8c527d7b7ce07104c8f27881baa6dc973353a7fe43164f75bf0bef747892134bc33266c7b8cd78a33d3bf3df4ba526e92bad7d594a503db92db2a0bb161209cbacdeda78259577c1f9eeb6c9330fc51de7e09e45709a1c118d707738a568bb0a164448d8e08f0985cba03249d742ab98f8ddc035144465952a5ba09e9eb73d55159aa7c3def5dcd74e92b3adc8edcd28e2f0c07faae642ff62df8b370f3895cca7871ae913d49e17a5754417bee77f18982b556d8afc97ce780aee09b45a26ce154408e5b749f927aa069b085d45c262683d80d23ae1ea7c85b06f1a86b2eca340e0e5d50f461bc1385d9960a44575895d7028f4a0c9d8162f76aafe3fe341989bcfb2814d37cf8547d0bc69244f915a98eeee867867f2e40e78768a09f62e57db1f7d500ed55ac8e2
def vTape : Nat := 0x7c3aeb7f42d74636aca5b3ba8ce705e2a909806d3c27eafe64f70d4f126f705101568934e8b85db3671d80f217be6c4f811dc1ba493925506148ffb448a4498520eea1e8755aa6dc0fb8003eebe3ece06d7ef9080d265983ede0a47df32f720030a2eb467d6d25e809df5bde0a729812958c1d74b26ac2afa731287064
def qTape : Nat := 0x1929852bb1603c68941b46c6c2e17434755d19c30706319db459961add45fe217db847d318fbc644014f2053ca19f3c6f6a187a47d7b21030820720ef084d41e8083caf1b4f087471c44486501b1b06d5320d0c8de922278512221df45fb51998070b01afa4576e1a474740313f00511515ee46ea41d6105c2f1a9086273184fc66451ef005d431bf7873fe1758c752b1d7e8577e21ce07110193b4792c22f4c808d1798477b11e2ec76891c43ca4b51e2bc68671e27c64391b60884361aaa88e521cb447965249e8868d1fe58732316428666c16fac65a61afec7c001bbfc50cd1d6ec865c1ad906fe11814848ca1b2606f901f9a053f51662854381b0e87ad31ba946b571a2e867f217f24611f1d180587718d5075541f5a482741912c7c191d85073e41ca0463101eb046d7b1d10c576d1ccf87ba41892c604118a9466c9159a86a931c238735d1c18c71cd1a3ec39d818e6085051ad1480421b18c69601cc208b921faf44c1c21cd868e6185c8748a1cec45f641b5646c3a15a1c51931599064001c3445316175b0592417fa0658f1b8d056881b07c740f188fc74eb1bfe05a2420894703b19b1876af1cf7c678514fe06c5f1a14858fb1634c7ecd15e0855721d6685a0e180dc7e4b1871482181ad6473a320dec792920a4079e7194886bf6173486daa1ceec86651d65857301d7a87df5187586d201831c4bb61bcbc73fd1f1c4592019b2c6289225c88cf7212cc79481fb1c80911b6647865
def leftRow (r : Fin 2) (i : Dt × Qt) : Nat := readWord uTape 10 (120*r.val+24*i.1.val+i.2.val) % 1009
def vWeight (r : Fin 2) (d : Dt) (g : Gt) : Nat := readWord vTape 10 (50*r.val+10*d.val+g.val) % 1009
def target (r : Fin 2) (t : Ot) (k : Gt) : Nat := if 10*t.val+k.val = 92+r.val then 1 else 0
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
end N92T6
end RectangularH3.BandCoordinate.Mixed1522
