import BandMixedFoldedData1522
import GaleDonorElimination1522
import PackedMatMul1312

namespace RectangularH3.BandCoordinate.Mixed1522
open Gale Matrix RectangularH3.Packet.G29Packed
open scoped BigOperators
namespace S76T0
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
abbrev β : Nat := 2^28
def uTape : Nat := 0x9c81a4e54573b6cdb3ddb91fda15b85b65995b348f32a9d18e1b05f384a959f6eb2ebab59a61a4a9ebb61d87ef08e3c126a1ae926f21be0044ed0ac1334e1848e49f2b3b06804fdae9ab45160dc57babfb98cde080bbf528bbebdacc51e1ec02e61fbfe84bf794eee043e1d651fa100c85d957ab4d5c0e7afad8ff35e62e3cdb004e34e3fe37d1965af78a1f469a0ec1040cb1a31d465c13542153b076e32e8133a8aea96f30a5053fcea6465cad991fc893b0c16579702534e5a1eb6ba7b70319d1f4c0c18ba86d9f2fa5f8d1849ae2fce9164150979b74242ec7c8f4c5e2d7b641c68cfb9dcdf8c01e63f63935d1e3179b86a6ebebc7b4fba891cd4b0cd5eca9a060af391dd7a42b2015e7afc27134cf8fb25c51fc621df154159acc0cc9453400ee4f219a4c4072268c6a
def vTape : Nat := 0x883947acc5f5ab913cb9521856e448ec2388bcf1e0513f45a409a5f9f7654667673acbeaa1483f7997ccc188001999fbdb3a5a564b571b82faee072e12010d414d47d229b0c5b948a9884053b34f5c936c6659a8bc5d814aa679cde158bb934120ff45f2f3ac280d54913316284fef430103cbd7c1c5c9c9c6a2b9b822
def qTape : Nat := 0x1ce2c517c1873476d01ceac793518c046e741c17069d71b3b0617a1ca705e221957c50c81a6906f0f14a6453ba180b8694216f8c6ec81eb107bae2077c79f21cecc42691911879651bc5884591be1c63851df988cf21ff2449cf22ff0601918aa8759f1b0545d6e1c71876c515f44558215c7c635d1c1a457c715f2c5ae31840864511d4e45ad41b3146d2615c706ab0196105559217706ddf18d1074d81fb3872bd16dac76631b7646c0a199c096cd19a2064ac1b27c5e7e1907472721659c81d9193506a3820c3471a01f5c4756116ee86edb180a0702f1b16485e91e0e453b81d7a083541a7706aad176c84eed1ab4c6fcf1e9185d211a668663a1f74495fb22bb484d31eb2082ce1bd946fc21d0b45881181786ace1e190792816e9877691c32076371a3b857d11b5a45856171904bb019aac6cf11374c56751953c727219dc078f72099482b12067083b71d0683e001857c7a8d1924076ad17ff05c661c39082b31e69445b621e5c6b9d18b6476911bfbc5bc21e52877d91586c55c1179a477d02102c66c71bbe867261ae6c778d2200c6d481ae0072dd17c0c706c1b36855ce20aa462e618ba8767220318737b17a48703b1999867a61836490fc19d6866291cd7c5a3d18a206ac91821c7cb9197e46e072119473ee1dac07401170746652189e466dd1ce987b5a1ce44538f1b92079af1735c673b16d4046441b30c69ae1d810535618f2068e71f5b48d7721a0882921da587d921aba470d0
def leftRow (r : Fin 2) (i : Dt × Qt) : Nat := readWord uTape 10 (120*r.val+24*i.1.val+i.2.val) % 1009
def vWeight (r : Fin 2) (d : Dt) (g : Gt) : Nat := readWord vTape 10 (50*r.val+10*d.val+g.val) % 1009
def target (r : Fin 2) (t : Ot) (k : Gt) : Nat := if 10*t.val+k.val = 76+r.val then 1 else 0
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
theorem packedD0 (r : Fin 2) (b : Fin 3) :
    let t : Ot := ⟨0+b.val, by omega⟩
    (∑ i : Idx, aNat r t i * pack β (List.ofFn (Hnat (.inr t) (coordinate i)))) =
    pack β (List.ofFn (target r t)) + 1009 * pack β (List.ofFn (quotient r t)) := by
  fin_cases r
  all_goals fin_cases b
  all_goals decide +kernel

theorem folded_matches_target1522 (r : Fin 2) (b : Fin 3) (k : Gt) :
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
end S76T0
end RectangularH3.BandCoordinate.Mixed1522
