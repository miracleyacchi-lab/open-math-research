import Band91Window2CActual1858
import BandW2Kernel1858
import Band91LastFreshStep1858
import Band91BlockSystemR41858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def band91W2Post1858 (_ : Fin 91) : Matrix (Fin 35) (Fin 5) (ZMod 1009) :=
  band91LastFreshPost1858 (band91W2Fresh1858 1) 1 band91W2Slot1858 BandW2Norm1858Kernel

theorem band91_window2_actual_carry1858
    (z : Band91Coeff1858) (hz : Band91CoeffSystem1858 z)
    (hold : bandCarry1818 z 4 5 band91W1Post1858) :
    bandCarry1818 z 6 7 band91W2Post1858 := by
  obtain ⟨u,hu,huz⟩ := hold
  have hOld : band91W2OldReader1858.mulVec u = z 4 := by
    rw [band91W2OldReaderPhysical1858]
    exact hu 4 (by decide) (by decide)
  let v : Fin 2 → Fin 11 → ZMod 1009 := fun j f =>
    z (band91W2Pick1858 j) (arm0Index1818 (.inr f))
  have hR (a : Fin 2) : (band91W2Fresh1858 a).mulVec (v a) = z (band91W2Pick1858 a) := by
    fin_cases a
    · exact arm5_kernel_reconstruct1818 (z 5) (hz.1 5)
    · exact arm6_kernel_reconstruct1818 (z 6) (hz.1 6)
  have hV : band91W2V1858.mulVec (bandJoin1818 u v ∘ band91W2Slot1858.symm) =
      fun i => ∑ k : Fin 91, raw91seed1.coordZ bandW2Donor1858FastLabel k * z k i := by
    funext i
    have e : (band91W2V1858.mulVec (bandJoin1818 u v ∘ band91W2Slot1858.symm)) i =
        (band91V1858 band91W2OldReader1858 band91W2Fresh1858 band91W2OldWeight1858 band91W2Weight1858).mulVec (bandJoin1818 u v) i :=
      band91W2Slot1858.symm.sum_comp (fun j => band91V1858 band91W2OldReader1858 band91W2Fresh1858 band91W2OldWeight1858 band91W2Weight1858 i j * bandJoin1818 u v j)
    rw [e,band91V_mulVec1858,hOld,
      band91_contiguous_support_sum1858 (p:=2) (lo:=5) (by decide) bandW2Donor1858FastLabel 4
        (by decide) z band91W2Support1858 i,band91W2OldWeightRead1858]
    apply congrArg (fun q : ZMod 1009 => band91W2OldWeight1858 * z 4 i + q)
    apply Finset.sum_congr rfl
    intro a _
    rw [hR a]
    exact congrArg (fun q : ZMod 1009 => q * (z (band91W2Pick1858 a)) i) (band91W2WeightRead1858 a).symm
  have hC : BandW2Norm1858C.mulVec (bandJoin1818 u v ∘ band91W2Slot1858.symm) = 0 := by
    rw [← band91W2CPhysical1858,← Matrix.mulVec_mulVec,hV]
    exact hz.2 2
  refine band91_last_fresh_step1858 z 5 7 6 u v band91W2Fresh1858 1
    BandW2Norm1858C BandW2Norm1858Kernel band91W2Slot1858 (fun f => BandW2Norm1858Ix (.inr f)) BandW2Kernel1858Reconstruct huz ?_ ?_ hC
  · intro i hlo hhi
    let a : Fin 2 := ⟨i.val-5,by omega⟩
    have hk : band91W2Pick1858 a = i := by
      apply Fin.ext
      change 5+(i.val-5)=i.val
      omega
    exact ⟨a,(hR a).trans (congrArg z hk)⟩
  · intro i hlo hhi
    have hk : i = 6 := Fin.ext (by omega)
    subst i
    exact hR 1

#print axioms band91_window2_actual_carry1858
end RectangularH3.LowDeficit.BAND
