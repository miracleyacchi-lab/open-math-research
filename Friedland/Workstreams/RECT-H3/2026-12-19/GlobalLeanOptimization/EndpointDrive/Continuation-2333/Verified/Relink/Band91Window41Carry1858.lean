import Band91Window41CActual1858
import BandW41Kernel1858
import Band91LastFreshStep1858
import Band91BlockSystemR41858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def band91W41Post1858 (_ : Fin 91) : Matrix (Fin 35) (Fin 0) (ZMod 1009) :=
  band91LastFreshPost1858 (band91W41Fresh1858 0) 0 band91W41Slot1858 BandW41Norm1858Kernel

theorem band91_window41_actual_carry1858
    (z : Band91Coeff1858) (hz : Band91CoeffSystem1858 z)
    (hold : bandCarry1818 z 89 90 band91W40Post1858) :
    bandCarry1818 z 91 91 band91W41Post1858 := by
  obtain ⟨u,hu,huz⟩ := hold
  have hOld : band91W41OldReader1858.mulVec u = z 89 := by
    rw [band91W41OldReader1858Actual]
    exact hu 89 (by decide) (by decide)
  let v : Fin 1 → Fin 11 → ZMod 1009 := fun j f =>
    z (band91W41Pick1858 j) (arm0Index1818 (.inr f))
  have hR (a : Fin 1) : (band91W41Fresh1858 a).mulVec (v a) = z (band91W41Pick1858 a) := by
    fin_cases a
    · exact arm90_kernel_reconstruct1818 (z 90) (hz.1 90)
  have hV : band91W41V1858.mulVec (bandJoin1818 u v ∘ band91W41Slot1858.symm) =
      fun i => ∑ k : Fin 91, raw91seed1.coordZ bandW41Donor1858FastLabel k * z k i := by
    funext i
    have e : (band91W41V1858.mulVec (bandJoin1818 u v ∘ band91W41Slot1858.symm)) i =
        (band91V1858 band91W41OldReader1858 band91W41Fresh1858 band91W41OldWeight1858 band91W41Weight1858).mulVec (bandJoin1818 u v) i :=
      band91W41Slot1858.symm.sum_comp (fun j => band91V1858 band91W41OldReader1858 band91W41Fresh1858 band91W41OldWeight1858 band91W41Weight1858 i j * bandJoin1818 u v j)
    rw [e,band91V_mulVec1858,hOld,
      band91_contiguous_support_sum1858 (p:=1) (lo:=90) (by decide) bandW41Donor1858FastLabel 89
        (by decide) z band91W41Support1858 i,band91W41OldWeightRead1858]
    apply congrArg (fun q : ZMod 1009 => band91W41OldWeight1858 * z 89 i + q)
    apply Finset.sum_congr rfl
    intro a _
    rw [hR a]
    exact congrArg (fun q : ZMod 1009 => q * (z (band91W41Pick1858 a)) i) (band91W41WeightRead1858 a).symm
  have hC : BandW41Norm1858C.mulVec (bandJoin1818 u v ∘ band91W41Slot1858.symm) = 0 := by
    rw [← band91W41CPhysical1858,← Matrix.mulVec_mulVec,hV]
    exact hz.2 41
  refine band91_last_fresh_step1858 z 90 91 91 u v band91W41Fresh1858 0
    BandW41Norm1858C BandW41Norm1858Kernel band91W41Slot1858 (fun f => BandW41Norm1858Ix (.inr f)) BandW41Kernel1858Reconstruct huz ?_ ?_ hC
  · intro i hlo hhi
    let a : Fin 1 := ⟨i.val-90,by omega⟩
    have hk : band91W41Pick1858 a = i := by
      apply Fin.ext
      change 90+(i.val-90)=i.val
      omega
    exact ⟨a,(hR a).trans (congrArg z hk)⟩
  · intro i hlo hhi
    omega

#print axioms band91_window41_actual_carry1858
end RectangularH3.LowDeficit.BAND
