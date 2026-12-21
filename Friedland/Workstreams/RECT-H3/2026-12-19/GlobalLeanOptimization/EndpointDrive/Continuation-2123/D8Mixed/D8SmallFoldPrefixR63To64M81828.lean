import D8SmallMixedData1552
import GaleDonorElimination1522
import PackedMatMul1312

namespace RectangularH3.D8Coordinate.Small1552
open Gale Matrix RectangularH3.Packet.G29Packed
open scoped BigOperators
namespace PrefixR63To64M8
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
abbrev β : Nat := 2^29
def uTape : Nat := 0xdb84320ecbdca58ab26a8821bf5e01a32ef285aea422a2777f8e6f998914d46e135a2a808310e09f1b67b28d3dbe7c0825c47bdea0ec0acdf45b4af485da769893b64ad7dd92a050621e5b8aa2e5c412c8e65e6254b818291ef50da2a80c93c9be1f0f0dde4ca4f48be1102e3f26100bd6f020d27d68ba00
def vTape : Nat := 0x2af840bb166e59fd77eaf28f3388353fe1853bb0
def qTape : Nat := 0xc1561bc003edc061d80cd5a176f82ecf05c360c66e14c5827ce863660a302135c02e638681e0d4ce1b1f8328305f2f0c03e1a3a4353e86e880a74e153d026040559209916150482b838548a0c41e17b2c218804abe0b38a16a18287e052ff0c6e21a5042fc286b760e57c19a68323c0747b0cbbe192a42c4b853b30e8561794830da86ef80cc5819e1834be070020bb3e1930c33fa05ec1
def leftRow (r : Fin 1) (i : Dt × Qt) : Nat := word uTape 10 (98*r.val+49*i.1.val+i.2.val) % 1009
def vWeight (r : Fin 1) (d : Dt) (g : Gt) : Nat := word vTape 10 (16*r.val+8*d.val+g.val) % 1009
def target (r : Fin 1) (t : Ot) (k : Gt) : Nat := if 8*t.val+k.val=63+r.val then 1 else 0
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
end PrefixR63To64M8
end RectangularH3.D8Coordinate.Small1552
