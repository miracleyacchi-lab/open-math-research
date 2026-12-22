import Band91Window16CActual1858
import BandW16Kernel1858
import Band91LastFreshStep1858
import Band91BlockSystemR41858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def band91W16Post1858 (_ : Fin 91) : Matrix (Fin 35) (Fin 10) (ZMod 1009) :=
  band91LastFreshPost1858 (band91W16Fresh1858 2) 2 band91W16Slot1858 BandW16Norm1858Kernel

theorem band91_window16_actual_carry1858
    (z : Band91Coeff1858) (hz : Band91CoeffSystem1858 z)
    (hold : bandCarry1818 z 34 35 band91W15Post1858) :
    bandCarry1818 z 37 38 band91W16Post1858 := by
  obtain ⟨u,hu,huz⟩ := hold
  have hOld : band91W16OldReader1858.mulVec u = z 34 := by
    rw [band91W16OldReader1858Actual]
    exact hu 34 (by decide) (by decide)
  let v : Fin 3 → Fin 11 → ZMod 1009 := fun j f =>
    z (band91W16Pick1858 j) (arm0Index1818 (.inr f))
  have hR (a : Fin 3) : (band91W16Fresh1858 a).mulVec (v a) = z (band91W16Pick1858 a) := by
    fin_cases a
    · exact arm35_kernel_reconstruct1818 (z 35) (hz.1 35)
    · exact arm36_kernel_reconstruct1818 (z 36) (hz.1 36)
    · exact arm37_kernel_reconstruct1818 (z 37) (hz.1 37)
  have hV : band91W16V1858.mulVec (bandJoin1818 u v ∘ band91W16Slot1858.symm) =
      fun i => ∑ k : Fin 91, raw91seed1.coordZ bandW16Donor1858FastLabel k * z k i := by
    funext i
    have e : (band91W16V1858.mulVec (bandJoin1818 u v ∘ band91W16Slot1858.symm)) i =
        (band91V1858 band91W16OldReader1858 band91W16Fresh1858 band91W16OldWeight1858 band91W16Weight1858).mulVec (bandJoin1818 u v) i :=
      band91W16Slot1858.symm.sum_comp (fun j => band91V1858 band91W16OldReader1858 band91W16Fresh1858 band91W16OldWeight1858 band91W16Weight1858 i j * bandJoin1818 u v j)
    rw [e,band91V_mulVec1858,hOld,
      band91_contiguous_support_sum1858 (p:=3) (lo:=35) (by decide) bandW16Donor1858FastLabel 34
        (by decide) z band91W16Support1858 i,band91W16OldWeightRead1858]
    apply congrArg (fun q : ZMod 1009 => band91W16OldWeight1858 * z 34 i + q)
    apply Finset.sum_congr rfl
    intro a _
    rw [hR a]
    exact congrArg (fun q : ZMod 1009 => q * (z (band91W16Pick1858 a)) i) (band91W16WeightRead1858 a).symm
  have hC : BandW16Norm1858C.mulVec (bandJoin1818 u v ∘ band91W16Slot1858.symm) = 0 := by
    rw [← band91W16CPhysical1858,← Matrix.mulVec_mulVec,hV]
    exact hz.2 16
  refine band91_last_fresh_step1858 z 35 38 37 u v band91W16Fresh1858 2
    BandW16Norm1858C BandW16Norm1858Kernel band91W16Slot1858 (fun f => BandW16Norm1858Ix (.inr f)) BandW16Kernel1858Reconstruct huz ?_ ?_ hC
  · intro i hlo hhi
    let a : Fin 3 := ⟨i.val-35,by omega⟩
    have hk : band91W16Pick1858 a = i := by
      apply Fin.ext
      change 35+(i.val-35)=i.val
      omega
    exact ⟨a,(hR a).trans (congrArg z hk)⟩
  · intro i hlo hhi
    have hk : i = 37 := Fin.ext (by omega)
    subst i
    exact hR 2

#print axioms band91_window16_actual_carry1858
end RectangularH3.LowDeficit.BAND
