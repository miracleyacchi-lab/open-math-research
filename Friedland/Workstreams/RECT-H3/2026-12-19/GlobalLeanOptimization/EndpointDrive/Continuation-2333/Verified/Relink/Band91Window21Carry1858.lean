import Band91Window21CActual1858
import BandW21Kernel1858
import Band91LastFreshStep1858
import Band91BlockSystemR41858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def band91W21Post1858 (_ : Fin 91) : Matrix (Fin 35) (Fin 0) (ZMod 1009) :=
  band91LastFreshPost1858 (band91W21Fresh1858 1) 1 band91W21Slot1858 BandW21Norm1858Kernel

theorem band91_window21_actual_carry1858
    (z : Band91Coeff1858) (hz : Band91CoeffSystem1858 z)
    (hold : bandCarry1818 z 45 46 band91W20Post1858) :
    bandCarry1818 z 48 48 band91W21Post1858 := by
  obtain ⟨u,hu,huz⟩ := hold
  have hOld : band91W21OldReader1858.mulVec u = z 45 := by
    rw [band91W21OldReader1858Actual]
    exact hu 45 (by decide) (by decide)
  let v : Fin 2 → Fin 11 → ZMod 1009 := fun j f =>
    z (band91W21Pick1858 j) (arm0Index1818 (.inr f))
  have hR (a : Fin 2) : (band91W21Fresh1858 a).mulVec (v a) = z (band91W21Pick1858 a) := by
    fin_cases a
    · exact arm46_kernel_reconstruct1818 (z 46) (hz.1 46)
    · exact arm47_kernel_reconstruct1818 (z 47) (hz.1 47)
  have hV : band91W21V1858.mulVec (bandJoin1818 u v ∘ band91W21Slot1858.symm) =
      fun i => ∑ k : Fin 91, raw91seed1.coordZ bandW21Donor1858FastLabel k * z k i := by
    funext i
    have e : (band91W21V1858.mulVec (bandJoin1818 u v ∘ band91W21Slot1858.symm)) i =
        (band91V1858 band91W21OldReader1858 band91W21Fresh1858 band91W21OldWeight1858 band91W21Weight1858).mulVec (bandJoin1818 u v) i :=
      band91W21Slot1858.symm.sum_comp (fun j => band91V1858 band91W21OldReader1858 band91W21Fresh1858 band91W21OldWeight1858 band91W21Weight1858 i j * bandJoin1818 u v j)
    rw [e,band91V_mulVec1858,hOld,
      band91_contiguous_support_sum1858 (p:=2) (lo:=46) (by decide) bandW21Donor1858FastLabel 45
        (by decide) z band91W21Support1858 i,band91W21OldWeightRead1858]
    apply congrArg (fun q : ZMod 1009 => band91W21OldWeight1858 * z 45 i + q)
    apply Finset.sum_congr rfl
    intro a _
    rw [hR a]
    exact congrArg (fun q : ZMod 1009 => q * (z (band91W21Pick1858 a)) i) (band91W21WeightRead1858 a).symm
  have hC : BandW21Norm1858C.mulVec (bandJoin1818 u v ∘ band91W21Slot1858.symm) = 0 := by
    rw [← band91W21CPhysical1858,← Matrix.mulVec_mulVec,hV]
    exact hz.2 21
  refine band91_last_fresh_step1858 z 46 48 48 u v band91W21Fresh1858 1
    BandW21Norm1858C BandW21Norm1858Kernel band91W21Slot1858 (fun f => BandW21Norm1858Ix (.inr f)) BandW21Kernel1858Reconstruct huz ?_ ?_ hC
  · intro i hlo hhi
    let a : Fin 2 := ⟨i.val-46,by omega⟩
    have hk : band91W21Pick1858 a = i := by
      apply Fin.ext
      change 46+(i.val-46)=i.val
      omega
    exact ⟨a,(hR a).trans (congrArg z hk)⟩
  · intro i hlo hhi
    omega

#print axioms band91_window21_actual_carry1858
end RectangularH3.LowDeficit.BAND
