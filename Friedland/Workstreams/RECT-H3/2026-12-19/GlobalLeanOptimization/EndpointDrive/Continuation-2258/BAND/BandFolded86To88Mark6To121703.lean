import BandMixedFoldedData1522
import GaleDonorElimination1522
import PackedMatMul1312

namespace RectangularH3.BandCoordinate.Mixed1522
open Gale Matrix RectangularH3.Packet.G29Packed
open scoped BigOperators
namespace N86T6
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
abbrev β : Nat := 2^28
def uTape : Nat := 0x81c8d19a6c9b5791d10db259922d1f661e147ca848b814e7db6c74adaa064dc135963a78d5cee82af55316ee8eeec6d337b684b2b318a47cd7134f36eccbd2a23bc2c68e580a635db0a3ae8a2c91fcfe90a7d688174ee340952a6344309339680d56397dbd57afa83b52f1af6e485d8736292a5ad4fdd0471a330219e8ce0f03d70b21229d91ee6dc52722d97fc47d892b098a4c1e4db0f3be128ec0804687d5998de8f826dd9acc79c8a119f0ecdc2b0f131e159760f5c415905481383484a273d49f1ebcb4ddd69da98428f1dd1cf0e3bee24afd4d87c133b9882a4c6a44a47245b9c199e3c4bd144006c1e4d81dd3c6495cf29de33625478c0c8a9629246023fbc500321f728e03158a242bb4539c2bba2c729333f4273293b164daea65d6eb8f6e5c9ac9a1bb2f5e0b17
def vTape : Nat := 0xa993e47d658c8be19c0d37c4b07dbf5b179eb0ef8905b53d822e956fab7d1eed5846ff96a8cdd0f161f16ad9f28ddcd4ae2fa9bed24a935c6c16c698e2a3113984dc98f1ba47c63120e69fa24851034cc23e4318e74b6c25b2410f717bfd41d8aba3b786696515e18c91dbd4cc40b11f1340e60fb108315842fbe7cb1f
def qTape : Nat := 0x1a7184d34183a470341d6d874e5186c873f51d4cc6da81d8d85fc81e08c650a198d44e081cedc7d82163f8633f188106c05164d06ae61dcec76a61eec0765d1b6f83dfd1ab8c84ee1e4e08e241d7686d5620160913f21eac534322cf45ff11a96479be1cfe85dff1b9e46da614fec53dd16d9071891e5345b681a1286240188ac6756202a064291cf54705418aac71171b9a45c6f22eb8717a17c2076c022b587a8d183a070111c6e86f6d1bf709a861bf0c65b01e62458d119dc477e018b9084181c4f47330230a07e3d20f5c768e167046c4614d206c311841489841bf184daf1af907846191f86c2a17df04fab19d806cb11c8e8550715dc055941cf787c0d1e620702a1b7946e4f18c54692d1cad05303189f0703c1b30c7aa71847078d21c6d86d441bdfc5f461d460666f194884dbd1b26c709f15cf85a6318a64656815b0c7ca020c2881d220e2082a11f82c473d19b5c788b1cae48aae1c6806969208bc8f4c213b050d32214860271843872e21a46058911ae247314138e051c816c1c77c31eff061da1b37060df17e246ed321dc86a5f19fd86f951709475871a8785a2b1f0b467dc17b9876e81eb586ffb145e86aab1bcb4652c184a081551ab905bee1b83c5a3a17fa4774d1732878ff18bc86a611f23c7a8a20280775716028682c1449c624f19f64814f1d48c50031c4bc8042198f466f3175c453781996470571ddbc5ce51451452031c06476ca1c81c6bb81a10c694817c985d79
def leftRow (r : Fin 2) (i : Dt × Qt) : Nat := readWord uTape 10 (120*r.val+24*i.1.val+i.2.val) % 1009
def vWeight (r : Fin 2) (d : Dt) (g : Gt) : Nat := readWord vTape 10 (50*r.val+10*d.val+g.val) % 1009
def target (r : Fin 2) (t : Ot) (k : Gt) : Nat := if 10*t.val+k.val = 86+r.val then 1 else 0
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
end N86T6
end RectangularH3.BandCoordinate.Mixed1522
