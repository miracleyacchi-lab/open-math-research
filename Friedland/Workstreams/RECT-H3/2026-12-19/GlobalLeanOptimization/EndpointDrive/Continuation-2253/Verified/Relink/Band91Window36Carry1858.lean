import Band91Window36CActual1858
import BandW36Kernel1858
import Band91LastFreshStep1858
import Band91BlockSystemR41858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def band91W36Post1858 (_ : Fin 91) : Matrix (Fin 35) (Fin 3) (ZMod 1009) :=
  band91LastFreshPost1858 (band91W36Fresh1858 1) 1 band91W36Slot1858 BandW36Norm1858Kernel

theorem band91_window36_actual_carry1858
    (z : Band91Coeff1858) (hz : Band91CoeffSystem1858 z)
    (hold : bandCarry1818 z 78 79 band91W35Post1858) :
    bandCarry1818 z 80 81 band91W36Post1858 := by
  obtain ⟨u,hu,huz⟩ := hold
  have hOld : band91W36OldReader1858.mulVec u = z 78 := by
    rw [band91W36OldReader1858Actual]
    exact hu 78 (by decide) (by decide)
  let v : Fin 2 → Fin 11 → ZMod 1009 := fun j f =>
    z (band91W36Pick1858 j) (arm0Index1818 (.inr f))
  have hR (a : Fin 2) : (band91W36Fresh1858 a).mulVec (v a) = z (band91W36Pick1858 a) := by
    fin_cases a
    · exact arm79_kernel_reconstruct1818 (z 79) (hz.1 79)
    · exact arm80_kernel_reconstruct1818 (z 80) (hz.1 80)
  have hV : band91W36V1858.mulVec (bandJoin1818 u v ∘ band91W36Slot1858.symm) =
      fun i => ∑ k : Fin 91, raw91seed1.coordZ bandW36Donor1858FastLabel k * z k i := by
    funext i
    have e : (band91W36V1858.mulVec (bandJoin1818 u v ∘ band91W36Slot1858.symm)) i =
        (band91V1858 band91W36OldReader1858 band91W36Fresh1858 band91W36OldWeight1858 band91W36Weight1858).mulVec (bandJoin1818 u v) i :=
      band91W36Slot1858.symm.sum_comp (fun j => band91V1858 band91W36OldReader1858 band91W36Fresh1858 band91W36OldWeight1858 band91W36Weight1858 i j * bandJoin1818 u v j)
    rw [e,band91V_mulVec1858,hOld,
      band91_contiguous_support_sum1858 (p:=2) (lo:=79) (by decide) bandW36Donor1858FastLabel 78
        (by decide) z band91W36Support1858 i,band91W36OldWeightRead1858]
    apply congrArg (fun q : ZMod 1009 => band91W36OldWeight1858 * z 78 i + q)
    apply Finset.sum_congr rfl
    intro a _
    rw [hR a]
    exact congrArg (fun q : ZMod 1009 => q * (z (band91W36Pick1858 a)) i) (band91W36WeightRead1858 a).symm
  have hC : BandW36Norm1858C.mulVec (bandJoin1818 u v ∘ band91W36Slot1858.symm) = 0 := by
    rw [← band91W36CPhysical1858,← Matrix.mulVec_mulVec,hV]
    exact hz.2 36
  refine band91_last_fresh_step1858 z 79 81 80 u v band91W36Fresh1858 1
    BandW36Norm1858C BandW36Norm1858Kernel band91W36Slot1858 (fun f => BandW36Norm1858Ix (.inr f)) BandW36Kernel1858Reconstruct huz ?_ ?_ hC
  · intro i hlo hhi
    let a : Fin 2 := ⟨i.val-79,by omega⟩
    have hk : band91W36Pick1858 a = i := by
      apply Fin.ext
      change 79+(i.val-79)=i.val
      omega
    exact ⟨a,(hR a).trans (congrArg z hk)⟩
  · intro i hlo hhi
    have hk : i = 80 := Fin.ext (by omega)
    subst i
    exact hR 1

#print axioms band91_window36_actual_carry1858
end RectangularH3.LowDeficit.BAND
