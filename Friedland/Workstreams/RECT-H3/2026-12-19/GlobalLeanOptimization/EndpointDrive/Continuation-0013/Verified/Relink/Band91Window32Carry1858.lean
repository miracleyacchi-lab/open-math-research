import Band91Window32CActual1858
import BandW32Kernel1858
import Band91LastFreshStep1858
import Band91BlockSystemR41858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def band91W32Post1858 (_ : Fin 91) : Matrix (Fin 35) (Fin 0) (ZMod 1009) :=
  band91LastFreshPost1858 (band91W32Fresh1858 1) 1 band91W32Slot1858 BandW32Norm1858Kernel

theorem band91_window32_actual_carry1858
    (z : Band91Coeff1858) (hz : Band91CoeffSystem1858 z)
    (hold : bandCarry1818 z 69 70 band91W31Post1858) :
    bandCarry1818 z 72 72 band91W32Post1858 := by
  obtain ⟨u,hu,huz⟩ := hold
  have hOld : band91W32OldReader1858.mulVec u = z 69 := by
    rw [band91W32OldReader1858Actual]
    exact hu 69 (by decide) (by decide)
  let v : Fin 2 → Fin 11 → ZMod 1009 := fun j f =>
    z (band91W32Pick1858 j) (arm0Index1818 (.inr f))
  have hR (a : Fin 2) : (band91W32Fresh1858 a).mulVec (v a) = z (band91W32Pick1858 a) := by
    fin_cases a
    · exact arm70_kernel_reconstruct1818 (z 70) (hz.1 70)
    · exact arm71_kernel_reconstruct1818 (z 71) (hz.1 71)
  have hV : band91W32V1858.mulVec (bandJoin1818 u v ∘ band91W32Slot1858.symm) =
      fun i => ∑ k : Fin 91, raw91seed1.coordZ bandW32Donor1858FastLabel k * z k i := by
    funext i
    have e : (band91W32V1858.mulVec (bandJoin1818 u v ∘ band91W32Slot1858.symm)) i =
        (band91V1858 band91W32OldReader1858 band91W32Fresh1858 band91W32OldWeight1858 band91W32Weight1858).mulVec (bandJoin1818 u v) i :=
      band91W32Slot1858.symm.sum_comp (fun j => band91V1858 band91W32OldReader1858 band91W32Fresh1858 band91W32OldWeight1858 band91W32Weight1858 i j * bandJoin1818 u v j)
    rw [e,band91V_mulVec1858,hOld,
      band91_contiguous_support_sum1858 (p:=2) (lo:=70) (by decide) bandW32Donor1858FastLabel 69
        (by decide) z band91W32Support1858 i,band91W32OldWeightRead1858]
    apply congrArg (fun q : ZMod 1009 => band91W32OldWeight1858 * z 69 i + q)
    apply Finset.sum_congr rfl
    intro a _
    rw [hR a]
    exact congrArg (fun q : ZMod 1009 => q * (z (band91W32Pick1858 a)) i) (band91W32WeightRead1858 a).symm
  have hC : BandW32Norm1858C.mulVec (bandJoin1818 u v ∘ band91W32Slot1858.symm) = 0 := by
    rw [← band91W32CPhysical1858,← Matrix.mulVec_mulVec,hV]
    exact hz.2 32
  refine band91_last_fresh_step1858 z 70 72 72 u v band91W32Fresh1858 1
    BandW32Norm1858C BandW32Norm1858Kernel band91W32Slot1858 (fun f => BandW32Norm1858Ix (.inr f)) BandW32Kernel1858Reconstruct huz ?_ ?_ hC
  · intro i hlo hhi
    let a : Fin 2 := ⟨i.val-70,by omega⟩
    have hk : band91W32Pick1858 a = i := by
      apply Fin.ext
      change 70+(i.val-70)=i.val
      omega
    exact ⟨a,(hR a).trans (congrArg z hk)⟩
  · intro i hlo hhi
    omega

#print axioms band91_window32_actual_carry1858
end RectangularH3.LowDeficit.BAND
