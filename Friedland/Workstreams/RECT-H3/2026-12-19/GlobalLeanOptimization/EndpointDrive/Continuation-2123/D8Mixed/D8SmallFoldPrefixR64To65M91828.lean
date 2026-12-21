import D8SmallMixedData1552
import GaleDonorElimination1522
import PackedMatMul1312

namespace RectangularH3.D8Coordinate.Small1552
open Gale Matrix RectangularH3.Packet.G29Packed
open scoped BigOperators
namespace PrefixR64To65M9
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
abbrev β : Nat := 2^29
def uTape : Nat := 0xc9376a4f4bb955ae1c0fbd89a2b091d85bb8dacfe0f00856e6a8ee7b254265d8ecaf23b7e7511128cc32c1b98f2b4a2b152555ab1c7ac300586b364ae1c5743d877139a1837c261447d4c727cf50c8f56db6728194f1cbd95d29e71d07688895a0c38fc9f53db3e82434e8c071fcf19a21b27a98faee11b5
def vTape : Nat := 0x36da0f82ef7153f6f3bf6a93cd13b7a4adaa85de
def qTape : Nat := 0xa0ec18d782a46068ed0bfaa165d83399867300aaec19e50341c05ab70aa58166442c3e8505c0cd6414fcc29eb0695d0a7a2142c42dff868ab0bfd818d842e6085f7d0a778161e830b705d1e0b96019c582c8805d760b40418e183071067250cf2c18c4023c1847bc0b5de166e828e105bc70bcd816afc27de05f9d0c4f2172583025063e90b7ee15b282c0684b800c68e15d502e9b060aa0e6621c6cc397c878050bec81aba8353b0638f
def leftRow (r : Fin 1) (i : Dt × Qt) : Nat := word uTape 10 (98*r.val+49*i.1.val+i.2.val) % 1009
def vWeight (r : Fin 1) (d : Dt) (g : Gt) : Nat := word vTape 10 (16*r.val+8*d.val+g.val) % 1009
def target (r : Fin 1) (t : Ot) (k : Gt) : Nat := if 8*t.val+k.val=64+r.val then 1 else 0
def quotient (r : Fin 1) (t : Ot) (k : Gt) : Nat := word qTape 19 (72*r.val+8*t.val+k.val)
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
theorem packedD0 (r : Fin 1) (b : Fin 9) :
    let t : Ot := ⟨0+b.val, by omega⟩
    (∑ i : Idx, aNat r t i * pack β (List.ofFn (Hnat (.inr t) (coordinate i)))) =
    pack β (List.ofFn (target r t)) + 1009 * pack β (List.ofFn (quotient r t)) := by
  fin_cases r; fin_cases b <;> decide +kernel

theorem folded_matches_target1522 (r : Fin 1) (b : Fin 9) (k : Gt) :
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
end PrefixR64To65M9
end RectangularH3.D8Coordinate.Small1552
