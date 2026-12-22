import Band91Window10CActual1858
import BandW10Kernel1858
import Band91LastFreshStep1858
import Band91BlockSystemR41858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def band91W10Post1858 (_ : Fin 91) : Matrix (Fin 35) (Fin 0) (ZMod 1009) :=
  band91LastFreshPost1858 (band91W10Fresh1858 1) 1 band91W10Slot1858 BandW10Norm1858Kernel

theorem band91_window10_actual_carry1858
    (z : Band91Coeff1858) (hz : Band91CoeffSystem1858 z)
    (hold : bandCarry1818 z 21 22 band91W9Post1858) :
    bandCarry1818 z 24 24 band91W10Post1858 := by
  obtain ⟨u,hu,huz⟩ := hold
  have hOld : band91W10OldReader1858.mulVec u = z 21 := by
    rw [band91W10OldReader1858Actual]
    exact hu 21 (by decide) (by decide)
  let v : Fin 2 → Fin 11 → ZMod 1009 := fun j f =>
    z (band91W10Pick1858 j) (arm0Index1818 (.inr f))
  have hR (a : Fin 2) : (band91W10Fresh1858 a).mulVec (v a) = z (band91W10Pick1858 a) := by
    fin_cases a
    · exact arm22_kernel_reconstruct1818 (z 22) (hz.1 22)
    · exact arm23_kernel_reconstruct1818 (z 23) (hz.1 23)
  have hV : band91W10V1858.mulVec (bandJoin1818 u v ∘ band91W10Slot1858.symm) =
      fun i => ∑ k : Fin 91, raw91seed1.coordZ bandW10Donor1858FastLabel k * z k i := by
    funext i
    have e : (band91W10V1858.mulVec (bandJoin1818 u v ∘ band91W10Slot1858.symm)) i =
        (band91V1858 band91W10OldReader1858 band91W10Fresh1858 band91W10OldWeight1858 band91W10Weight1858).mulVec (bandJoin1818 u v) i :=
      band91W10Slot1858.symm.sum_comp (fun j => band91V1858 band91W10OldReader1858 band91W10Fresh1858 band91W10OldWeight1858 band91W10Weight1858 i j * bandJoin1818 u v j)
    rw [e,band91V_mulVec1858,hOld,
      band91_contiguous_support_sum1858 (p:=2) (lo:=22) (by decide) bandW10Donor1858FastLabel 21
        (by decide) z band91W10Support1858 i,band91W10OldWeightRead1858]
    apply congrArg (fun q : ZMod 1009 => band91W10OldWeight1858 * z 21 i + q)
    apply Finset.sum_congr rfl
    intro a _
    rw [hR a]
    exact congrArg (fun q : ZMod 1009 => q * (z (band91W10Pick1858 a)) i) (band91W10WeightRead1858 a).symm
  have hC : BandW10Norm1858C.mulVec (bandJoin1818 u v ∘ band91W10Slot1858.symm) = 0 := by
    rw [← band91W10CPhysical1858,← Matrix.mulVec_mulVec,hV]
    exact hz.2 10
  refine band91_last_fresh_step1858 z 22 24 24 u v band91W10Fresh1858 1
    BandW10Norm1858C BandW10Norm1858Kernel band91W10Slot1858 (fun f => BandW10Norm1858Ix (.inr f)) BandW10Kernel1858Reconstruct huz ?_ ?_ hC
  · intro i hlo hhi
    let a : Fin 2 := ⟨i.val-22,by omega⟩
    have hk : band91W10Pick1858 a = i := by
      apply Fin.ext
      change 22+(i.val-22)=i.val
      omega
    exact ⟨a,(hR a).trans (congrArg z hk)⟩
  · intro i hlo hhi
    omega

#print axioms band91_window10_actual_carry1858
end RectangularH3.LowDeficit.BAND
