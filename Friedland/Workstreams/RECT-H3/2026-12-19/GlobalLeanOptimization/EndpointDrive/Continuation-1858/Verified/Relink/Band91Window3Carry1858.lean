import Band91Window3CActual1858
import BandW3Kernel1858
import Band91LastFreshStep1858
import Band91BlockSystemR41858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def band91W3Post1858 (_ : Fin 91) : Matrix (Fin 35) (Fin 3) (ZMod 1009) :=
  band91LastFreshPost1858 (band91W3Fresh1858 1) 1 band91W3Slot1858 BandW3Norm1858Kernel

theorem band91_window3_actual_carry1858
    (z : Band91Coeff1858) (hz : Band91CoeffSystem1858 z)
    (hold : bandCarry1818 z 6 7 band91W2Post1858) :
    bandCarry1818 z 8 9 band91W3Post1858 := by
  obtain ⟨u,hu,huz⟩ := hold
  have hOld : band91W3OldReader1858.mulVec u = z 6 := by
    rw [band91W3OldReader1858Actual]
    exact hu 6 (by decide) (by decide)
  let v : Fin 2 → Fin 11 → ZMod 1009 := fun j f =>
    z (band91W3Pick1858 j) (arm0Index1818 (.inr f))
  have hR (a : Fin 2) : (band91W3Fresh1858 a).mulVec (v a) = z (band91W3Pick1858 a) := by
    fin_cases a
    · exact arm7_kernel_reconstruct1818 (z 7) (hz.1 7)
    · exact arm8_kernel_reconstruct1818 (z 8) (hz.1 8)
  have hV : band91W3V1858.mulVec (bandJoin1818 u v ∘ band91W3Slot1858.symm) =
      fun i => ∑ k : Fin 91, raw91seed1.coordZ bandW3Donor1858FastLabel k * z k i := by
    funext i
    have e : (band91W3V1858.mulVec (bandJoin1818 u v ∘ band91W3Slot1858.symm)) i =
        (band91V1858 band91W3OldReader1858 band91W3Fresh1858 band91W3OldWeight1858 band91W3Weight1858).mulVec (bandJoin1818 u v) i :=
      band91W3Slot1858.symm.sum_comp (fun j => band91V1858 band91W3OldReader1858 band91W3Fresh1858 band91W3OldWeight1858 band91W3Weight1858 i j * bandJoin1818 u v j)
    rw [e,band91V_mulVec1858,hOld,
      band91_contiguous_support_sum1858 (p:=2) (lo:=7) (by decide) bandW3Donor1858FastLabel 6
        (by decide) z band91W3Support1858 i,band91W3OldWeightRead1858]
    apply congrArg (fun q : ZMod 1009 => band91W3OldWeight1858 * z 6 i + q)
    apply Finset.sum_congr rfl
    intro a _
    rw [hR a]
    exact congrArg (fun q : ZMod 1009 => q * (z (band91W3Pick1858 a)) i) (band91W3WeightRead1858 a).symm
  have hC : BandW3Norm1858C.mulVec (bandJoin1818 u v ∘ band91W3Slot1858.symm) = 0 := by
    rw [← band91W3CPhysical1858,← Matrix.mulVec_mulVec,hV]
    exact hz.2 3
  refine band91_last_fresh_step1858 z 7 9 8 u v band91W3Fresh1858 1
    BandW3Norm1858C BandW3Norm1858Kernel band91W3Slot1858 (fun f => BandW3Norm1858Ix (.inr f)) BandW3Kernel1858Reconstruct huz ?_ ?_ hC
  · intro i hlo hhi
    let a : Fin 2 := ⟨i.val-7,by omega⟩
    have hk : band91W3Pick1858 a = i := by
      apply Fin.ext
      change 7+(i.val-7)=i.val
      omega
    exact ⟨a,(hR a).trans (congrArg z hk)⟩
  · intro i hlo hhi
    have hk : i = 8 := Fin.ext (by omega)
    subst i
    exact hR 1

#print axioms band91_window3_actual_carry1858
end RectangularH3.LowDeficit.BAND
