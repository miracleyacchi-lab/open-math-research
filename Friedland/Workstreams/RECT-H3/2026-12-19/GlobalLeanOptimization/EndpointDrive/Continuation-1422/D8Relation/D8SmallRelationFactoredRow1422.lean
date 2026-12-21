import D8SharedHData1422
import D8GaleShared57_1422
import PackedMatMul1312

namespace RectangularH3.Case3aD8Gale
open Gale Matrix
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
abbrev betaR1422 : Nat := 2^27
def paddedSmallU1422 (r : Fin 2) (e : Fin 57) : Nat :=
  ((0x296bdfc2ab617224314fd1564931a87f2d58f695bd28efb93ad9577a8b5a8a53fa6847a141249ee8411e8529657c421ca6a48d86cc83e86d5a444af05198f95205955381a9a561b5f836b6ddbc52eadaab1c712a758f9fbad7539a8f0d1fab9b2a683cdee24f25ea5d3d77793c7c16cc8ad81eb798470f9d66c130f389e333c023d5e1f64d54bf31bc320c68 >>> (10*(57*r.val+e.val))) % 1024) % 1009
private def weightsR (t : I2) (e : Fin 57) : Nat :=
  (paddedSmallU1422 0 e * (L2 0 t).toNat + paddedSmallU1422 1 e * (L2 1 t).toNat) % 1009
private def hr (t : I2) (e : Fin 57) (k : Fin 8) : Nat :=
  sharedHnat1422 (smallSlots1422 t) e k
private def rr (t : I2) (k : Fin 8) : Nat := if (finSumFinEquiv t).val=0 ∧ k=0 then 1 else 0
private def quotWords : Array Nat := #[0x1aab0a964621c2e7a185f0c160569436d6,0x17a20d1b4571c2d2d189a8cc7c5ade2fad,0x19be0b81c59d0329a1c040bcd049dc3091,0x12ae0a9385522292a13b10b0e057ce2b34,0x1a750ae1c647c2c0116af8afcc48602d02,0x194c0ece85db0389e1a280cb0468282fba,0x18070ac4c510c2bef18588ca505e1e3546,0x1a3d8c5b84ebe2a2a17950bf4059e0302c,0x14390be505b3e2bc515a58d8984baa34fa,0x10320937847982845108708174435627a4,0x16a18c4d464562eba16940a50c5df42792,0x16eb0ad2c5e4e35e2158f0e1046f7a29d0,0x15e20b550685c2d8a17e90cb745d1a2fcc,0x16ef8b5606426258f16ef0c34453c82bb1]
private def qr (t : I2) (k : Fin 8) : Nat :=
  ((quotWords[(finSumFinEquiv t).val]! >>> (17*k.val)) % 131072)
private def wr (t : I2) (e : Fin 57) := pack betaR1422 (List.ofFn (hr t e))
/-- Check eight lanes at a time after summing the two donor weights, rather
than building a separate 112-by-112 matrix of materialized selected entries. -/
private theorem packedR : ∀ t : I2, (∑ e : Fin 57, weightsR t e * wr t e) =
    pack betaR1422 (List.ofFn (rr t)) + 1009*pack betaR1422 (List.ofFn (qr t)) := by
  decide +kernel
private theorem hR (t : I2) (k : Fin 8) :
    (∑ e, (weightsR t e : ZMod 1009) * (hr t e k : ZMod 1009)) = (rr t k : ZMod 1009) := by
  apply zmod_product_row_of_exact_pack (B:=betaR1422) (p:=1009) (by decide)
    (weightsR t) (hr t) (rr t) (qr t)
  · intro j
    calc
      _ ≤ ∑ i : Fin 57, 1009*1009 := Finset.sum_le_sum fun i _ =>
        Nat.mul_le_mul (Nat.le_of_lt (Nat.mod_lt _ (by decide))) (Nat.le_of_lt (sharedHnat_bound1422 _ _ _))
      _ = 57*(1009*1009) := by simp
      _ < betaR1422 := by decide
  · intro j; unfold rr; split <;> decide
  · intro j
    have hq : qr t j < 131072 := Nat.mod_lt _ (by decide)
    change _ < 134217728
    unfold rr
    split <;> omega
  · exact packedR t

private theorem L2_nonnegative : ∀ r t, 0 ≤ L2 r t := by decide +kernel
private theorem cast_weightsR (t : I2) (e : Fin 57) :
    (weightsR t e : ZMod 1009) =
      (paddedSmallU1422 0 e : ZMod 1009) * (L2 0 t : ZMod 1009) +
      (paddedSmallU1422 1 e : ZMod 1009) * (L2 1 t : ZMod 1009) := by
  have hc (i : Fin 2) : ((L2 i t).toNat : ZMod 1009) = (L2 i t : ZMod 1009) := by
    simpa only [Int.cast_natCast] using
      congrArg (fun x : ℤ => (x : ZMod 1009)) (Int.toNat_of_nonneg (L2_nonnegative i t))
  simp only [weightsR, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, hc]

theorem small_relation_padded_first_inverse_row1422 (t : I2) (k : Fin 8) :
    (∑ r : Fin 2 × Fin 57, (paddedSmallU1422 r.1 r.2 : ZMod 1009) *
      galeReduced1422 L2 (sharedH1422 ∘ smallSlots1422) r (t,k)) =
        (if (finSumFinEquiv t).val=0 ∧ k=0 then 1 else 0) := by
  change (∑ r : Fin 2 × Fin 57, (paddedSmallU1422 r.1 r.2 : ZMod 1009) *
    ((L2 r.1 t : ZMod 1009) * (hr t r.2 k : ZMod 1009))) = _
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simpa [Fin.sum_univ_two, cast_weightsR, rr, add_mul, mul_assoc] using hR t k

#print axioms small_relation_padded_first_inverse_row1422
end RectangularH3.Case3aD8Gale
