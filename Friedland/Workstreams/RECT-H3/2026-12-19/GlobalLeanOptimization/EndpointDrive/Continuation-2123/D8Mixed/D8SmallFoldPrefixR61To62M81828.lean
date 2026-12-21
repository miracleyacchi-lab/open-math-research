import D8SmallMixedData1552
import GaleDonorElimination1522
import PackedMatMul1312

namespace RectangularH3.D8Coordinate.Small1552
open Gale Matrix RectangularH3.Packet.G29Packed
open scoped BigOperators
namespace PrefixR61To62M8
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
abbrev β : Nat := 2^29
def uTape : Nat := 0x3826499f417d34f6a1e8c7fbb616827067538bb6050fe28650876338cc787f80f766c99e9cd787dcba8251888172d967fb5685bc85f8f69a392dddcbdb18212ccb0420da96874b76c5b071ecf347e4ec90da0a3720e7cafcd9e1a80f156d1e6ad4133a899b38d5ae0e22a4feb4390ce772374e6dd6a66043
def vTape : Nat := 0x732d652dbb2fe2fc87e9701797f869e3ae56fb48
def qTape : Nat := 0xb79c1ea943b86869890b9f418bb02fb3058b70bcd014e202bde865310a84415fac2c4d06b8d0b5bc177582bac859b90a27e170902e3805d1b0a50817f3029b1855500b39218b482b18053610c92a17544226d043010afe21597427cc055e60af1e16ddc27c005eaf0c6fa17bb02e72065ae0cc52188c82d69850690d44216bac345d870000c10e1aaf83391066550a856166f031ad059ba
def leftRow (r : Fin 1) (i : Dt × Qt) : Nat := word uTape 10 (98*r.val+49*i.1.val+i.2.val) % 1009
def vWeight (r : Fin 1) (d : Dt) (g : Gt) : Nat := word vTape 10 (16*r.val+8*d.val+g.val) % 1009
def target (r : Fin 1) (t : Ot) (k : Gt) : Nat := if 8*t.val+k.val=61+r.val then 1 else 0
def quotient (r : Fin 1) (t : Ot) (k : Gt) : Nat := word qTape 19 (64*r.val+8*t.val+k.val)
abbrev Idx := Dt × (Qt ⊕ Gt)
def coordinate (i : Idx) : Et := Sum.elim (eta i.1) (pi i.1) i.2
def aNat (r : Fin 1) (t : Ot) (i : Idx) : Nat :=
  ((L i.1 (.inr t)).toNat * Sum.elim (fun q => leftRow r (i.1,q)) (vWeight r i.1) i.2) % 1009
theorem lPos (d : Dt) (t : Ot) : 0 ≤ L d (.inr t) := by exact Int.natCast_nonneg _
theorem vCast (r : Fin 1) : ∀ d g, (vWeight r d g : ZMod 1009) =
    -(∑ q : Qt, (leftRow r (d,q) : ZMod 1009) * H (.inl d) (eta d q) g) := by fin_cases r; decide +kernel
theorem aCast (r : Fin 1) (d : Dt) (t : Ot) (i : Qt ⊕ Gt) :
    (aNat r t (d,i) : ZMod 1009) =
      (L d (.inr t) : ZMod 1009) *
        Sum.elim (fun q => (leftRow r (d,q) : ZMod 1009)) (fun g => (vWeight r d g : ZMod 1009)) i := by
  have hl : ((L d (.inr t)).toNat : ZMod 1009) = (L d (.inr t) : ZMod 1009) := by
    simpa only [Int.cast_natCast] using
      congrArg (fun x : Int => (x : ZMod 1009)) (Int.toNat_of_nonneg (lPos _ _))
  cases i <;> simp only [aNat, ZMod.natCast_mod, Nat.cast_mul, hl, Sum.elim_inl, Sum.elim_inr]
theorem packedD0 (r : Fin 1) (b : Fin 8) :
    let t : Ot := ⟨0+b.val, by omega⟩
    (∑ i : Idx, aNat r t i * pack β (List.ofFn (Hnat (.inr t) (coordinate i)))) =
    pack β (List.ofFn (target r t)) + 1009 * pack β (List.ofFn (quotient r t)) := by
  fin_cases r; fin_cases b <;> decide +kernel

theorem folded_matches_target1522 (r : Fin 1) (b : Fin 8) (k : Gt) :
    let t : Ot := ⟨0+b.val, by omega⟩
    (∑ i : Idx, (aNat r t i : ZMod 1009) * H (.inr t) (coordinate i) k) =
      (target r t k : ZMod 1009) := by
  let t : Ot := ⟨0+b.val, by omega⟩
  have hh := zmod_product_row_of_exact_pack (B:=β) (p:=1009) (by decide)
    (aNat r t) (fun i => Hnat (.inr t) (coordinate i)) (target r t) (quotient r t)
  have hb (j : Gt) : (∑ i : Idx, aNat r t i * Hnat (.inr t) (coordinate i) j) < β := by
    calc
      _ ≤ ∑ _ : Idx, 1008*1008 := Finset.sum_le_sum fun i _ =>
        Nat.mul_le_mul (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))) (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide)))
      _ = 114*(1008*1008) := by simp
      _ < β := by decide
  have htarget (j : Gt) : target r t j < 1009 := by unfold target; split <;> decide
  have hcarry (j : Gt) : target r t j + 1009*quotient r t j < β := by
    have hq : quotient r t j < 2^19 := Nat.mod_lt _ (by decide)
    change _ < 536870912
    unfold target
    split <;> omega
  have hp := hh hb htarget hcarry (packedD0 r b) k
  simpa only [cast_Hnat] using hp

#print axioms folded_matches_target1522
end
end PrefixR61To62M8
end RectangularH3.D8Coordinate.Small1552
