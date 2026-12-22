import Band91Window5CActual1858
import BandW5Kernel1858
import Band91LastFreshStep1858
import Band91BlockSystemR41858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def band91W5Post1858 (_ : Fin 91) : Matrix (Fin 35) (Fin 10) (ZMod 1009) :=
  band91LastFreshPost1858 (band91W5Fresh1858 2) 2 band91W5Slot1858 BandW5Norm1858Kernel

theorem band91_window5_actual_carry1858
    (z : Band91Coeff1858) (hz : Band91CoeffSystem1858 z)
    (hold : bandCarry1818 z 10 11 band91W4Post1858) :
    bandCarry1818 z 13 14 band91W5Post1858 := by
  obtain ⟨u,hu,huz⟩ := hold
  have hOld : band91W5OldReader1858.mulVec u = z 10 := by
    rw [band91W5OldReader1858Actual]
    exact hu 10 (by decide) (by decide)
  let v : Fin 3 → Fin 11 → ZMod 1009 := fun j f =>
    z (band91W5Pick1858 j) (arm0Index1818 (.inr f))
  have hR (a : Fin 3) : (band91W5Fresh1858 a).mulVec (v a) = z (band91W5Pick1858 a) := by
    fin_cases a
    · exact arm11_kernel_reconstruct1818 (z 11) (hz.1 11)
    · exact arm12_kernel_reconstruct1818 (z 12) (hz.1 12)
    · exact arm13_kernel_reconstruct1818 (z 13) (hz.1 13)
  have hV : band91W5V1858.mulVec (bandJoin1818 u v ∘ band91W5Slot1858.symm) =
      fun i => ∑ k : Fin 91, raw91seed1.coordZ bandW5Donor1858FastLabel k * z k i := by
    funext i
    have e : (band91W5V1858.mulVec (bandJoin1818 u v ∘ band91W5Slot1858.symm)) i =
        (band91V1858 band91W5OldReader1858 band91W5Fresh1858 band91W5OldWeight1858 band91W5Weight1858).mulVec (bandJoin1818 u v) i :=
      band91W5Slot1858.symm.sum_comp (fun j => band91V1858 band91W5OldReader1858 band91W5Fresh1858 band91W5OldWeight1858 band91W5Weight1858 i j * bandJoin1818 u v j)
    rw [e,band91V_mulVec1858,hOld,
      band91_contiguous_support_sum1858 (p:=3) (lo:=11) (by decide) bandW5Donor1858FastLabel 10
        (by decide) z band91W5Support1858 i,band91W5OldWeightRead1858]
    apply congrArg (fun q : ZMod 1009 => band91W5OldWeight1858 * z 10 i + q)
    apply Finset.sum_congr rfl
    intro a _
    rw [hR a]
    exact congrArg (fun q : ZMod 1009 => q * (z (band91W5Pick1858 a)) i) (band91W5WeightRead1858 a).symm
  have hC : BandW5Norm1858C.mulVec (bandJoin1818 u v ∘ band91W5Slot1858.symm) = 0 := by
    rw [← band91W5CPhysical1858,← Matrix.mulVec_mulVec,hV]
    exact hz.2 5
  refine band91_last_fresh_step1858 z 11 14 13 u v band91W5Fresh1858 2
    BandW5Norm1858C BandW5Norm1858Kernel band91W5Slot1858 (fun f => BandW5Norm1858Ix (.inr f)) BandW5Kernel1858Reconstruct huz ?_ ?_ hC
  · intro i hlo hhi
    let a : Fin 3 := ⟨i.val-11,by omega⟩
    have hk : band91W5Pick1858 a = i := by
      apply Fin.ext
      change 11+(i.val-11)=i.val
      omega
    exact ⟨a,(hR a).trans (congrArg z hk)⟩
  · intro i hlo hhi
    have hk : i = 13 := Fin.ext (by omega)
    subst i
    exact hR 2

#print axioms band91_window5_actual_carry1858
end RectangularH3.LowDeficit.BAND
