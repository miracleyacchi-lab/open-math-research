import BandMixedFoldedData1522
import GaleDonorElimination1522
import PackedMatMul1312

namespace RectangularH3.BandCoordinate.Mixed1522
open Gale Matrix RectangularH3.Packet.G29Packed
open scoped BigOperators
namespace R0T2
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
abbrev β : Nat := 2^28
def uTape : Nat := 0xda0fa0d219d43966b8c1c0078fb4714ce4b1fc06bcf89af10ef2add1ae8a0ae721f28eb29da25e4f4b28cc741c7a54f07d75929785b96bcdde9ce0145089cb653284aa9b928f7a27c4689e48c0120f1c22d020560417e0182761d024caa45d444279b4d6e4fcafa311d71b17c6aceb3cdfa5dbe8d883e3ea252d0fb19320df58ab815e9dd7112fbdfd48af03e0abe79305a713dfa6d1
def vTape : Nat := 0xf80b0d2658548afd948d630b64d11306776609b8e823564dd9d60833eb3bf0c44d8be7c589e8d0831f10b9449c8a912dca7f8fb0235486c5a32cd2d597f51
def qTape : Nat := 0x19b5451df16e8470da1cedc70be17a5873db1b0546ca51d75866f11fe0866691b68055cb1d4f0777d18cb85df217d006f45173d470631f3647fd5202847ce21ca6840da196e475ed1902878031a61c63541cf20860020f803f3121f7869a518d407e171e7ac60c01ce0c70b2156ac5ae5168606c641f5985c9918ae056ee18f74639c1ce7063be1be987b1b18ed477a91d8cc5e7423c7073071add08296226f07c96188bc6ef21ddb8669d1bec094cc1c3d4654b197d0570216be06b4916dc076b416fe8659e1d57c6eeb221f07f831b11070d31946c77ed1ee248abd1eb945f4d1ac0075c0168885fc615ffc48ce1a5a46b8b1ce644deb1a6a067f3212cc801a1ea807bc81bd3472ae19b4c6863
def leftRow (r : Fin 1) (i : Dt × Qt) : Nat := readWord uTape 10 (120*r.val+24*i.1.val+i.2.val) % 1009
def vWeight (r : Fin 1) (d : Dt) (g : Gt) : Nat := readWord vTape 10 (50*r.val+10*d.val+g.val) % 1009
def target (r : Fin 1) (t : Ot) (k : Gt) : Nat := if 10*t.val+k.val = 0+r.val then 1 else 0
def quotient (r : Fin 1) (t : Ot) (k : Gt) : Nat := readWord qTape 18 (120*r.val+10*t.val+k.val)
abbrev Idx := Dt × (Qt ⊕ Gt)
def coordinate (i : Idx) : Et := Sum.elim (eta i.1) (pi i.1) i.2
def aNat (r : Fin 1) (t : Ot) (i : Idx) : Nat :=
  ((L i.1 (.inr t)).toNat * Sum.elim (fun q => leftRow r (i.1,q)) (vWeight r i.1) i.2) % 1009

theorem vCast : ∀ (r : Fin 1) d g, (vWeight r d g : ZMod 1009) =
    -(∑ q : Qt, (leftRow r (d,q) : ZMod 1009) * H (.inl d) (eta d q) g) := by decide +kernel
theorem aCast (r : Fin 1) (d : Dt) (t : Ot) (i : Qt ⊕ Gt) :
    (aNat r t (d,i) : ZMod 1009) =
      (L d (.inr t) : ZMod 1009) *
        Sum.elim (fun q => (leftRow r (d,q) : ZMod 1009)) (fun g => (vWeight r d g : ZMod 1009)) i := by
  have hl : ((L d (.inr t)).toNat : ZMod 1009) = (L d (.inr t) : ZMod 1009) := by
    simpa only [Int.cast_natCast] using
      congrArg (fun x : Int => (x : ZMod 1009)) (Int.toNat_of_nonneg (lPos _ _))
  cases i <;> simp only [aNat, ZMod.natCast_mod, Nat.cast_mul, hl, Sum.elim_inl, Sum.elim_inr]
private theorem packedD0Point (b : Fin 10) :
    let r : Fin 1 := 0

    let t : Ot := ⟨2+b.val, by omega⟩
    (∑ i : Idx, aNat r t i * pack β (List.ofFn (Hnat (.inr t) (coordinate i)))) =
    pack β (List.ofFn (target r t)) + 1009 * pack β (List.ofFn (quotient r t)) := by
  fin_cases b <;> decide +kernel

theorem folded_matches_target1522 (r : Fin 1) (b : Fin 10) (k : Gt) :
    let t : Ot := ⟨2+b.val, by omega⟩
    (∑ i : Idx, (aNat r t i : ZMod 1009) * H (.inr t) (coordinate i) k) =
      (target r t k : ZMod 1009) := by
  let t : Ot := ⟨2+b.val, by omega⟩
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
  have hm : r = 0 := Subsingleton.elim _ _
  have hp := hh hb htarget hcarry (hm.symm ▸ packedD0Point b) k
  change (∑ i : Idx, (aNat r t i : ZMod 1009) * H (.inr t) (coordinate i) k) =
    (target r t k : ZMod 1009) at hp
  exact hp

#print axioms folded_matches_target1522
end
end R0T2
end RectangularH3.BandCoordinate.Mixed1522
