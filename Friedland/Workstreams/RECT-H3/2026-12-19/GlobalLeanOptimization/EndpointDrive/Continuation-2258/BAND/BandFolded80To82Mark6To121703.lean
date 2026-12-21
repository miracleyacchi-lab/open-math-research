import BandMixedFoldedData1522
import GaleDonorElimination1522
import PackedMatMul1312

namespace RectangularH3.BandCoordinate.Mixed1522
open Gale Matrix RectangularH3.Packet.G29Packed
open scoped BigOperators
namespace N80T6
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
abbrev β : Nat := 2^28
def uTape : Nat := 0xe8e9c7b42d0612967e3909e8759dae241edb69e949e5652e53b68feb7c5017585d7eecf9b073608546489c0310b816d6cfafde6686e8de16265ed96efa1d5e0806714961663f3df3283ed4854d7126963e682c5e6f988b3f896d3d9e6575bd54146563863be3af5c77a0a30c11df9cf2ebfa10ef453d40f6a21dfe900b43c18136ee963ebad4c2664e7339c606bdd22e403b995062e10ee375f6f8d6d1233e3d19591d5bbcc128dbf24c7801b5bb5fc1dab030b5f14b52dbb26489249524684b824817306eaa137657015e4faa6a2cf185fcab6f19da59ea421f7c83b363d940bfc4357a2070881837706714280d5ce1b798a5bb7e8c5a5a7d0373600f92f5f6a42b0e27f51a56185fdd53724847650e061f5acfb96e80211586981745adb9b167d8586bc0b9fdf46fc47bbf
def vTape : Nat := 0xcd45ada31b0a03237d0c21dc5c146f823475fb748b99dad5e2fb6b22448ad34222bc970bc8748537f62aa4543eeef7c1ad5f2b5fc567c2b8fd79fc88010c6a57ef0739e44732f11b09148919d95f0b8a1d3559750ef98a10ba6fef6846671be4cb2a73dcc44c2ad988e4a5edd15a21d846d5febf350dc9435a248edef9
def qTape : Nat := 0x1acf85294160f869ef1c3e472c817c6077e41b6b06fa71b68c5a9e1bd445abf174c049ca1abd86e8b148c4547417740667e16fe06e861d77472341af4472471a43c38ee1790c70bb187247d14184045eba1cbd87f4b1e180445f20ca866521840c693d1c0c057db1b0a467fb14fe445b614f4c67d41d65852ad18a805ded18cb460bf1ef7c5dc71a34471b01891875e01af74591721b3c68e61802075a71d7e86b9e15bac61ab16d145f0f165108710183285dab1c5f05ad51878c7462174847a251a96867362130075231f5b476f0173846bb4170f068631c38c804b20a0c4dca1b6447f901862465d3183184fbb1aab86be61ee0859c817c085ebe1e91c89b81f23c7bbe1c42078e01873c6c1c19e844ce11505068881ace46b7a162286b1f18fe86d6e1cc0867a11ebf86cb41a77453411c6a87213180145ed6181746b881676077221e7b877391e4dc75eb1b6283fc616d6c71d11970078a018d74627f1cc8c7e2b1de20492623c30678d1b11075ea1ec88643c1f7807ba3187945df5172547a2120f0462571b130671e19dec6e6a214206d501a3f06761156086b2119f7450b620194688817134711a22efc7be91999877fd1de2870a71d74899551cc186c761a8c857c0168dc73b2158b4765118f5868d01e2cc6da41e06c774a1558c6a7116a606be21a19c80cf1cb5055161d2e87cef1a650693d18c10511d1cf0870761fda45b0d1a85868b11fa1090a320434845c1d1407b9f196f46fe8
def leftRow (r : Fin 2) (i : Dt × Qt) : Nat := readWord uTape 10 (120*r.val+24*i.1.val+i.2.val) % 1009
def vWeight (r : Fin 2) (d : Dt) (g : Gt) : Nat := readWord vTape 10 (50*r.val+10*d.val+g.val) % 1009
def target (r : Fin 2) (t : Ot) (k : Gt) : Nat := if 10*t.val+k.val = 80+r.val then 1 else 0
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
end N80T6
end RectangularH3.BandCoordinate.Mixed1522
