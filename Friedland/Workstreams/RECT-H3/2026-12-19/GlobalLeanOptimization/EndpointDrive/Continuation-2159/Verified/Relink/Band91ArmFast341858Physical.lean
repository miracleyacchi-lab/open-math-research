import Band91ArmFast341858PhysicalPackedData2159

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
private theorem ArmFast341858WeightRead (k : Fin 24) (i : Fin 13) : bandArmWeight1858 34 k i = ArmFast341858Weight k i := by
  by_cases hk : k.val < 12 <;> simp only [bandArmWeight1858,ArmFast341858Weight,hk,if_true,if_false,ArmFast341858XRead,ArmFast341858YRead]
theorem ArmFast341858RawExact (k : Fin 24) : armRawNat1818 34 k = ArmFast341858Nat k :=
  band91_arm_raw_read_of_packed1858 34 k (ArmFast341858Nat k) (ArmFast341858Quo k)
    (fun _ => Nat.mod_lt _ (by decide)) (fun _ => Nat.mod_lt _ (by decide))
    (by simpa only [ArmFast341858WeightRead] using ArmFast341858Packed k)

theorem ArmFast341858PhysicalExact (k : Fin 24) (v : Fin 35) :
    armPhysical1818 34 k v = (ArmFast341858Nat k v : ZMod 1009) := by
  rw [← armRawNat_cast1818,ArmFast341858RawExact]

theorem ArmFast341858AllPackedReads (k : Fin 24) : pack betaArm1818 (List.ofFn (armRawNat1818 34 k)) = ArmFast341858Word k := by
  rw [ArmFast341858RawExact,ArmFast341858ReadWord]

#print axioms ArmFast341858PhysicalExact
#print axioms ArmFast341858AllPackedReads
end RectangularH3.LowDeficit.BAND
