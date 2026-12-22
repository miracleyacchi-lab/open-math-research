import Band91Window13CActual1858
import BandW13Kernel1858
import Band91LastFreshStep1858
import Band91BlockSystemR41858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def band91W13Post1858 (_ : Fin 91) : Matrix (Fin 35) (Fin 5) (ZMod 1009) :=
  band91LastFreshPost1858 (band91W13Fresh1858 1) 1 band91W13Slot1858 BandW13Norm1858Kernel

theorem band91_window13_actual_carry1858
    (z : Band91Coeff1858) (hz : Band91CoeffSystem1858 z)
    (hold : bandCarry1818 z 28 29 band91W12Post1858) :
    bandCarry1818 z 30 31 band91W13Post1858 := by
  obtain ⟨u,hu,huz⟩ := hold
  have hOld : band91W13OldReader1858.mulVec u = z 28 := by
    rw [band91W13OldReader1858Actual]
    exact hu 28 (by decide) (by decide)
  let v : Fin 2 → Fin 11 → ZMod 1009 := fun j f =>
    z (band91W13Pick1858 j) (arm0Index1818 (.inr f))
  have hR (a : Fin 2) : (band91W13Fresh1858 a).mulVec (v a) = z (band91W13Pick1858 a) := by
    fin_cases a
    · exact arm29_kernel_reconstruct1818 (z 29) (hz.1 29)
    · exact arm30_kernel_reconstruct1818 (z 30) (hz.1 30)
  have hV : band91W13V1858.mulVec (bandJoin1818 u v ∘ band91W13Slot1858.symm) =
      fun i => ∑ k : Fin 91, raw91seed1.coordZ bandW13Donor1858FastLabel k * z k i := by
    funext i
    have e : (band91W13V1858.mulVec (bandJoin1818 u v ∘ band91W13Slot1858.symm)) i =
        (band91V1858 band91W13OldReader1858 band91W13Fresh1858 band91W13OldWeight1858 band91W13Weight1858).mulVec (bandJoin1818 u v) i :=
      band91W13Slot1858.symm.sum_comp (fun j => band91V1858 band91W13OldReader1858 band91W13Fresh1858 band91W13OldWeight1858 band91W13Weight1858 i j * bandJoin1818 u v j)
    rw [e,band91V_mulVec1858,hOld,
      band91_contiguous_support_sum1858 (p:=2) (lo:=29) (by decide) bandW13Donor1858FastLabel 28
        (by decide) z band91W13Support1858 i,band91W13OldWeightRead1858]
    apply congrArg (fun q : ZMod 1009 => band91W13OldWeight1858 * z 28 i + q)
    apply Finset.sum_congr rfl
    intro a _
    rw [hR a]
    exact congrArg (fun q : ZMod 1009 => q * (z (band91W13Pick1858 a)) i) (band91W13WeightRead1858 a).symm
  have hC : BandW13Norm1858C.mulVec (bandJoin1818 u v ∘ band91W13Slot1858.symm) = 0 := by
    rw [← band91W13CPhysical1858,← Matrix.mulVec_mulVec,hV]
    exact hz.2 13
  refine band91_last_fresh_step1858 z 29 31 30 u v band91W13Fresh1858 1
    BandW13Norm1858C BandW13Norm1858Kernel band91W13Slot1858 (fun f => BandW13Norm1858Ix (.inr f)) BandW13Kernel1858Reconstruct huz ?_ ?_ hC
  · intro i hlo hhi
    let a : Fin 2 := ⟨i.val-29,by omega⟩
    have hk : band91W13Pick1858 a = i := by
      apply Fin.ext
      change 29+(i.val-29)=i.val
      omega
    exact ⟨a,(hR a).trans (congrArg z hk)⟩
  · intro i hlo hhi
    have hk : i = 30 := Fin.ext (by omega)
    subst i
    exact hR 1

#print axioms band91_window13_actual_carry1858
end RectangularH3.LowDeficit.BAND
