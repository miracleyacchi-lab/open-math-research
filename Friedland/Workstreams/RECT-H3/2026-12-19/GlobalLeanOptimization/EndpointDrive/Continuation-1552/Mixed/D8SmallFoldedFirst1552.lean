import D8SmallMixedData1552
import GaleDonorElimination1522
import PackedMatMul1312

namespace RectangularH3.D8Coordinate.Small1552
open Gale Matrix RectangularH3.Packet.G29Packed
open scoped BigOperators
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
abbrev β : Nat := 2^28
def uTape : Nat := 0x36b1a7b28994145af700148386fe96557c355fec1ac2acb580b0788ae06fdf0494660b6a598ab5f07ab7b6e7ba4ef887b653b50381cd32d6e88e88fbb7d2f8e742ea0d47c8e1d2c5e885c211dec72188b6b2bc1e6cbf35300f9568b6cb4f40f4de8a0203269fc621947f4ed2fe684bfad7a004870e30e31a
def vTape : Nat := 0xd74cbebf087a2b71d2b2128bec9d5f6adea5958
def qTape : Nat := 0x180d851ec179c85e3e1944064ff15088501819ca45b6815fec66441945458bc15ec8612712ab85cd214eb04f5b1319856d514b505eca165d05acb1629465b51693855b9178a0622916b5c6cfb1ce6462b51743c5b5b16ac85c40191a456f11622867c61597c52a11771467921888465eb15db86335173005d50177e4644f1422c570f12e9c59cb14400583114eb457b11c2406bf81316055ca194bc6016161285c8f17e7c5e911594c655d1a91c655f180b867cb1801c607b171304e7b1a8cc5bd819934627b170b0622817b20638b132e85841175885a29
def leftRow (i : Dt × Qt) : Nat := word uTape 10 (49*i.1.val+i.2.val) % 1009
def vWeight (d : Dt) (g : Gt) : Nat := word vTape 10 (8*d.val+g.val) % 1009
def target (t : Ot) (k : Gt) : Nat := if t = 0 ∧ k=0 then 1 else 0
def quotient (t : Ot) (k : Gt) : Nat := word qTape 18 (8*t.val+k.val)
abbrev Idx := Dt × (Qt ⊕ Gt)
def coordinate (i : Idx) : Et := Sum.elim (eta i.1) (pi i.1) i.2
def aNat (t : Ot) (i : Idx) : Nat :=
  ((L i.1 (.inr t)).toNat * Sum.elim (fun q => leftRow (i.1,q)) (vWeight i.1) i.2) % 1009
theorem lPos : ∀ (d : Dt) (t : Ot), 0 ≤ L d (.inr t) := by decide +kernel
theorem vCast : ∀ d g, (vWeight d g : ZMod 1009) =
    -(∑ q : Qt, (leftRow (d,q) : ZMod 1009) * H (.inl d) (eta d q) g) := by decide +kernel
theorem aCast (d : Dt) (t : Ot) (i : Qt ⊕ Gt) :
    (aNat t (d,i) : ZMod 1009) =
      (L d (.inr t) : ZMod 1009) *
        Sum.elim (fun q => (leftRow (d,q) : ZMod 1009)) (fun g => (vWeight d g : ZMod 1009)) i := by
  have hl : ((L d (.inr t)).toNat : ZMod 1009) = (L d (.inr t) : ZMod 1009) := by
    simpa only [Int.cast_natCast] using
      congrArg (fun x : Int => (x : ZMod 1009)) (Int.toNat_of_nonneg (lPos _ _))
  cases i <;> simp only [aNat, ZMod.natCast_mod, Nat.cast_mul, hl, Sum.elim_inl, Sum.elim_inr]
theorem packedD0 : ∀ b : Fin 2,
    let t : Ot := Fin.castLE (by decide : 2≤12) b
    (∑ i : Idx, aNat t i * pack β (List.ofFn (Hnat (.inr t) (coordinate i)))) =
    pack β (List.ofFn (target t)) + 1009 * pack β (List.ofFn (quotient t)) := by
  decide +kernel

theorem folded_matches_target1522 (b : Fin 2) (k : Gt) :
    let t : Ot := Fin.castLE (by decide : 2≤12) b
    (∑ i : Idx, (aNat t i : ZMod 1009) * H (.inr t) (coordinate i) k) =
      (target t k : ZMod 1009) := by
  let t : Ot := Fin.castLE (by decide : 2≤12) b
  have hh := zmod_product_row_of_exact_pack (B:=β) (p:=1009) (by decide)
    (aNat t) (fun i => Hnat (.inr t) (coordinate i)) (target t) (quotient t)
  have hb (j : Gt) : (∑ i : Idx, aNat t i * Hnat (.inr t) (coordinate i) j) < β := by
    calc
      _ ≤ ∑ _ : Idx, 1008*1008 := Finset.sum_le_sum fun i _ =>
        Nat.mul_le_mul (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))) (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide)))
      _ = 114*(1008*1008) := by simp
      _ < β := by decide
  have htarget (j : Gt) : target t j < 1009 := by unfold target; split <;> decide
  have hcarry (j : Gt) : target t j + 1009*quotient t j < β := by
    have hq : quotient t j < 2^18 := Nat.mod_lt _ (by decide)
    change _ < 268435456
    unfold target
    split <;> omega
  have hp := hh hb htarget hcarry (packedD0 b) k
  simpa only [cast_Hnat] using hp

#print axioms folded_matches_target1522
end
end RectangularH3.D8Coordinate.Small1552
