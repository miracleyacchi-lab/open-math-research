import Band91PairWideRead1858
import G29PackedProductRow
import BandNormalizedKernelBridge1200

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def bandArmWeight1858 (t : Fin 134) (k : Fin 24) (i : Fin 13) : Nat :=
  if k.val < 12 then armCoordYN1818 t i else armCoordXN1818 t i

def bandArmPair1858 (k : Fin 24) (i : Fin 13) (v : Fin 35) : Nat :=
  if hk : k.val < 12 then pairNat1818 ⟨k.val+1,by omega⟩ i v
  else pairNat1818 i ⟨k.val-11,by omega⟩ v

def bandArmPairWord1858 (k : Fin 24) (i : Fin 13) : Nat :=
  if hk : k.val < 12 then pairWideWord1858 ⟨k.val+1,by omega⟩ i
  else pairWideWord1858 i ⟨k.val-11,by omega⟩

theorem bandArmPairWord_read1858 (k : Fin 24) (i : Fin 13) :
    pack betaArm1818 (List.ofFn (bandArmPair1858 k i)) = bandArmPairWord1858 k i := by
  by_cases hk : k.val < 12
  · have e : bandArmPair1858 k i = pairNat1818 ⟨k.val+1,by omega⟩ i := by
      funext j
      simp only [bandArmPair1858,hk,dite_true]
    rw [e]
    simp only [bandArmPairWord1858,hk,dite_true,pairWideRead1858]
  · have e : bandArmPair1858 k i = fun v => pairNat1818 i ⟨k.val-11,by omega⟩ v := by
      funext j
      simp only [bandArmPair1858,hk,dite_false]
    rw [e]
    simp only [bandArmPairWord1858,hk,dite_false,pairWideRead1858]

theorem bandArmWeight_lt1858 (t : Fin 134) (k : Fin 24) (i : Fin 13) :
    bandArmWeight1858 t k i < 1009 := by
  unfold bandArmWeight1858
  split <;> simp only [armCoordXN1818,armCoordYN1818] <;> split <;> first | decide | exact Nat.mod_lt _ (by decide)

theorem bandArmPair_lt1858 (k : Fin 24) (i : Fin 13) (v : Fin 35) :
    bandArmPair1858 k i v < 1009 := by
  unfold bandArmPair1858
  split <;> exact Nat.mod_lt _ (by decide)

theorem armRawNat_sum1858 (t : Fin 134) (k : Fin 24) (v : Fin 35) :
    armRawNat1818 t k v = (∑ i : Fin 13, bandArmWeight1858 t k i * bandArmPair1858 k i v) % 1009 := by
  by_cases hk : k.val < 12 <;> simp only [armRawNat1818,bandArmWeight1858,bandArmPair1858,hk,dite_true,dite_false,if_true,if_false]

/-- Shared physical row decoder. Each concrete arm checks thirteen weighted
whole-word summands, not 35 repetitions of thirteen physical coordinates. -/
theorem band91_arm_raw_read_of_packed1858 (t : Fin 134) (k : Fin 24)
    (r q : Fin 35 → Nat)
    (hr : ∀ j, r j < 1009) (hq : ∀ j, q j < 32768)
    (hp : (∑ i : Fin 13, bandArmWeight1858 t k i * bandArmPairWord1858 k i) =
      pack betaArm1818 (List.ofFn r) + 1009 * pack betaArm1818 (List.ofFn q)) :
    armRawNat1818 t k = r := by
  have hfield := zmod_product_row_of_exact_pack (B:=betaArm1818) (p:=1009)
    (by decide) (bandArmWeight1858 t k) (bandArmPair1858 k) r q
    (by
      intro j
      calc
        _ ≤ ∑ _i : Fin 13, 1008*1008 := by
          apply Finset.sum_le_sum
          intro i _
          exact Nat.mul_le_mul (Nat.le_of_lt_succ (bandArmWeight_lt1858 t k i))
            (Nat.le_of_lt_succ (bandArmPair_lt1858 k i j))
        _ < betaArm1818 := by decide +kernel)
    hr (by intro j; have := hr j; have := hq j; change _ < 33554432; omega)
    (by simpa only [bandArmPairWord_read1858] using hp)
  funext j
  rw [armRawNat_sum1858]
  have f : ((∑ i : Fin 13, bandArmWeight1858 t k i * bandArmPair1858 k i j : Nat) : ZMod 1009) = (r j : ZMod 1009) := by
    simpa only [Nat.cast_sum,Nat.cast_mul] using hfield j
  have e := congrArg ZMod.val f
  simp only [ZMod.val_natCast] at e
  rw [Nat.mod_eq_of_lt (hr j)] at e
  exact e

#print axioms band91_arm_raw_read_of_packed1858
end RectangularH3.LowDeficit.BAND
