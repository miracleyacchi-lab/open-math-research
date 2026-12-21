import BandMixedFoldedData1522
import GaleDonorElimination1522
import PackedMatMul1312

namespace RectangularH3.BandCoordinate.Mixed1522
open Gale Matrix RectangularH3.Packet.G29Packed
open scoped BigOperators
namespace N98T0
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
abbrev β : Nat := 2^28
def uTape : Nat := 0x62903556f59c7bc5df59c1266940a7b48e9b0a5ff60377cc19bb56bc995de6a341c94c570060f73ce35d3d6a0ef151f97b1f57c62cf95ca1235078f4997d212c586c902416f6c23ce9b0efec9253f555739d84a471d2f3eeb4d81ac4cacb21a763027a22be3926f5bbc7fbe7dade1e763fac2ee60663d64817c90f4c3a57e192ed2ff04551aa265db0e23acc71c1922a9937bb69de05d027445072e93de59c38c2d32f58617a5ebb65a2ccfcde7ce581912db35c4e61761ba53feab71d6dcf6be85d82efc946fbe3e7b9dba28eb094c70f224c30cde442af3259ba1eeb4d6cb9adc2fb0e3067ce1dc24e371aa7ec432f632bbd7a4d763004a4a334c5164d4f7e15e2f21f06db861ed2baecab9062a8d17038ba15d1e34fd627529bd6067cf98115d2733e138b152fcc78bcb3
def vTape : Nat := 0xdc14801800d290d49c45800bb8766d0cc4f3c088b5ceba2d19fb9c8c44b9ee75d2ae742d50b9523dc0a9e9887af96a6cc7e042f7927541c7830318f7c7a9f2ef7dbeca146f0a4e98ad8dd749f5388f4413a6696e693f6070b687aea8dd788021d729ae521d0628d3eff7fa03bfd4552f370bb24e51a1b02e1e6c1e35fa
def qTape : Nat := 0x1c2985c1a18a2874fb1fad47c371983087591c0387ff71bcc45ff41e40c68f919e4452ee1baf47659175a8612b19dac6a7e1638c74811ed687c571f9807be91c38040ce1977c7c96192ec7c9a174685c721d34486221e2fc498a24a946d091c10479411f084647a1fc007638173c454f21aaf079e02178864e21c9ac6cc91c61c744b21fc06ff219d18667e170846b711b094569721b746764179b0752e2169c7eac18b34759d1db806e3a1ab009f071d0d06bb01ee58591018c18842f175c885be1ae707bcf22b1476721d0886cc414ee867a216d2c648f19eac769c18f6c49301d68882d018f7475851920048c419bc073cf1df08544314d3453341ad0c6cf91a2506778168dc5e6a15c2453921b0085adc16ee46b7b1b634746617b0872161a480701d1a08459af1bba45e55182444d071b90478bf15c74531716bf46a56193207e792115482e91ef047f3f1b904411f171ac719118d547507187385db41bee0795b1d37045ff23fa467da19dfc74611d1f85e941d3987a991631857351572c6ce61bef05c9b19984632c1873865871e4b062381bc106d75147b8684b195c050aa1f92c62d6163d06fa21ed7c6deb16b50697718f90645e18ea08c33185745c2d1b7385c8b184e06912187f47bfa18c50600b1f2f4743b200046dd11675867aa148cc644d1a7e082e11d1244c851ccc87d4e19ec46ec3197a052e6198346fd31e1e4553e18b48627f2039094ea214dc80d41f1d07baf1a2847195
def leftRow (r : Fin 2) (i : Dt × Qt) : Nat := readWord uTape 10 (120*r.val+24*i.1.val+i.2.val) % 1009
def vWeight (r : Fin 2) (d : Dt) (g : Gt) : Nat := readWord vTape 10 (50*r.val+10*d.val+g.val) % 1009
def target (r : Fin 2) (t : Ot) (k : Gt) : Nat := if 10*t.val+k.val = 98+r.val then 1 else 0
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
end N98T0
end RectangularH3.BandCoordinate.Mixed1522
