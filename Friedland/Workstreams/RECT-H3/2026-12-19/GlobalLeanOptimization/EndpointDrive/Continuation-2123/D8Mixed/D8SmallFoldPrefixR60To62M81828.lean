import D8SmallMixedData1552
import GaleDonorElimination1522
import PackedMatMul1312

namespace RectangularH3.D8Coordinate.Small1552
open Gale Matrix RectangularH3.Packet.G29Packed
open scoped BigOperators
namespace PrefixR60To62M8
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
abbrev β : Nat := 2^29
def uTape : Nat := 0x3826499f417d34f6a1e8c7fbb616827067538bb6050fe28650876338cc787f80f766c99e9cd787dcba8251888172d967fb5685bc85f8f69a392dddcbdb18212ccb0420da96874b76c5b071ecf347e4ec90da0a3720e7cafcd9e1a80f156d1e6ad4133a899b38d5ae0e22a4feb4390ce772374e6dd6a6604300000bb1f79e1cc34fcba08d99ff0990e7fa056a4d3f08f8c61777944ce4151edcaa06ed43e5dd914368193456bc764d8a1d282bf1bd4b7a2e64709634a3fd11e0be1050fd65bb10d35930e8c1101ea7b36ad473889924d14d8b36f5e9e83b57974e2896b985743c2f1042eef67e58474b4c12df8233c7421bf65
def vTape : Nat := 0x732d652dbb2fe2fc87e9701797f869e3ae56fb48aefc63bd2c53b0e710eac34d78568e09fb1d15f8
def qTape : Nat := 0xb79c1ea943b86869890b9f418bb02fb3058b70bcd014e202bde865310a84415fac2c4d06b8d0b5bc177582bac859b90a27e170902e3805d1b0a50817f3029b1855500b39218b482b18053610c92a17544226d043010afe21597427cc055e60af1e16ddc27c005eaf0c6fa17bb02e72065ae0cc52188c82d69850690d44216bac345d870000c10e1aaf83391066550a856166f031ad059ba0aa621b4b03836061240bb2a15adc2cf785a500d74e179682d59072f90b8b614de8338c8744a0b0c418d602a788575009f7e167142e7285a3d0baa0181842c5f060a20b4fa18984309305df20cd5417ab0216f0451e0b052153c82a9b054e00c00618d7829ad064bb0c634182b0310886b010d68a1b8c032b5857a70f470194d4352e0751d0b5f61a7542f19868420a4a4169002c8c85484
def leftRow (r : Fin 2) (i : Dt × Qt) : Nat := word uTape 10 (98*r.val+49*i.1.val+i.2.val) % 1009
def vWeight (r : Fin 2) (d : Dt) (g : Gt) : Nat := word vTape 10 (16*r.val+8*d.val+g.val) % 1009
def target (r : Fin 2) (t : Ot) (k : Gt) : Nat := if 8*t.val+k.val=60+r.val then 1 else 0
def quotient (r : Fin 2) (t : Ot) (k : Gt) : Nat := word qTape 19 (64*r.val+8*t.val+k.val)
abbrev Idx := Dt × (Qt ⊕ Gt)
def coordinate (i : Idx) : Et := Sum.elim (eta i.1) (pi i.1) i.2
def aNat (r : Fin 2) (t : Ot) (i : Idx) : Nat :=
  ((L i.1 (.inr t)).toNat * Sum.elim (fun q => leftRow r (i.1,q)) (vWeight r i.1) i.2) % 1009
theorem lPos (d : Dt) (t : Ot) : 0 ≤ L d (.inr t) := by exact Int.natCast_nonneg _
theorem vCast (r : Fin 2) : ∀ d g, (vWeight r d g : ZMod 1009) =
    -(∑ q : Qt, (leftRow r (d,q) : ZMod 1009) * H (.inl d) (eta d q) g) := by fin_cases r <;> decide +kernel
theorem aCast (r : Fin 2) (d : Dt) (t : Ot) (i : Qt ⊕ Gt) :
    (aNat r t (d,i) : ZMod 1009) =
      (L d (.inr t) : ZMod 1009) *
        Sum.elim (fun q => (leftRow r (d,q) : ZMod 1009)) (fun g => (vWeight r d g : ZMod 1009)) i := by
  have hl : ((L d (.inr t)).toNat : ZMod 1009) = (L d (.inr t) : ZMod 1009) := by
    simpa only [Int.cast_natCast] using
      congrArg (fun x : Int => (x : ZMod 1009)) (Int.toNat_of_nonneg (lPos _ _))
  cases i <;> simp only [aNat, ZMod.natCast_mod, Nat.cast_mul, hl, Sum.elim_inl, Sum.elim_inr]
theorem packedD0 (r : Fin 2) (b : Fin 8) :
    let t : Ot := ⟨0+b.val, by omega⟩
    (∑ i : Idx, aNat r t i * pack β (List.ofFn (Hnat (.inr t) (coordinate i)))) =
    pack β (List.ofFn (target r t)) + 1009 * pack β (List.ofFn (quotient r t)) := by
  fin_cases r <;> fin_cases b <;> decide +kernel

theorem folded_matches_target1522 (r : Fin 2) (b : Fin 8) (k : Gt) :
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
end PrefixR60To62M8
end RectangularH3.D8Coordinate.Small1552
