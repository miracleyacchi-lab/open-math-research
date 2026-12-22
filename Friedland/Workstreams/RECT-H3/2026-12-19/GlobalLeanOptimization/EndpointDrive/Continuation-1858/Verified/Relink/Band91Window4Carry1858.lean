import Band91Window4CActual1858
import BandW4Kernel1858
import Band91LastFreshStep1858
import Band91BlockSystemR41858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def band91W4Post1858 (_ : Fin 91) : Matrix (Fin 35) (Fin 1) (ZMod 1009) :=
  band91LastFreshPost1858 (band91W4Fresh1858 1) 1 band91W4Slot1858 BandW4Norm1858Kernel

theorem band91_window4_actual_carry1858
    (z : Band91Coeff1858) (hz : Band91CoeffSystem1858 z)
    (hold : bandCarry1818 z 8 9 band91W3Post1858) :
    bandCarry1818 z 10 11 band91W4Post1858 := by
  obtain ⟨u,hu,huz⟩ := hold
  have hOld : band91W4OldReader1858.mulVec u = z 8 := by
    rw [band91W4OldReader1858Actual]
    exact hu 8 (by decide) (by decide)
  let v : Fin 2 → Fin 11 → ZMod 1009 := fun j f =>
    z (band91W4Pick1858 j) (arm0Index1818 (.inr f))
  have hR (a : Fin 2) : (band91W4Fresh1858 a).mulVec (v a) = z (band91W4Pick1858 a) := by
    fin_cases a
    · exact arm9_kernel_reconstruct1818 (z 9) (hz.1 9)
    · exact arm10_kernel_reconstruct1818 (z 10) (hz.1 10)
  have hV : band91W4V1858.mulVec (bandJoin1818 u v ∘ band91W4Slot1858.symm) =
      fun i => ∑ k : Fin 91, raw91seed1.coordZ bandW4Donor1858FastLabel k * z k i := by
    funext i
    have e : (band91W4V1858.mulVec (bandJoin1818 u v ∘ band91W4Slot1858.symm)) i =
        (band91V1858 band91W4OldReader1858 band91W4Fresh1858 band91W4OldWeight1858 band91W4Weight1858).mulVec (bandJoin1818 u v) i :=
      band91W4Slot1858.symm.sum_comp (fun j => band91V1858 band91W4OldReader1858 band91W4Fresh1858 band91W4OldWeight1858 band91W4Weight1858 i j * bandJoin1818 u v j)
    rw [e,band91V_mulVec1858,hOld,
      band91_contiguous_support_sum1858 (p:=2) (lo:=9) (by decide) bandW4Donor1858FastLabel 8
        (by decide) z band91W4Support1858 i,band91W4OldWeightRead1858]
    apply congrArg (fun q : ZMod 1009 => band91W4OldWeight1858 * z 8 i + q)
    apply Finset.sum_congr rfl
    intro a _
    rw [hR a]
    exact congrArg (fun q : ZMod 1009 => q * (z (band91W4Pick1858 a)) i) (band91W4WeightRead1858 a).symm
  have hC : BandW4Norm1858C.mulVec (bandJoin1818 u v ∘ band91W4Slot1858.symm) = 0 := by
    rw [← band91W4CPhysical1858,← Matrix.mulVec_mulVec,hV]
    exact hz.2 4
  refine band91_last_fresh_step1858 z 9 11 10 u v band91W4Fresh1858 1
    BandW4Norm1858C BandW4Norm1858Kernel band91W4Slot1858 (fun f => BandW4Norm1858Ix (.inr f)) BandW4Kernel1858Reconstruct huz ?_ ?_ hC
  · intro i hlo hhi
    let a : Fin 2 := ⟨i.val-9,by omega⟩
    have hk : band91W4Pick1858 a = i := by
      apply Fin.ext
      change 9+(i.val-9)=i.val
      omega
    exact ⟨a,(hR a).trans (congrArg z hk)⟩
  · intro i hlo hhi
    have hk : i = 10 := Fin.ext (by omega)
    subst i
    exact hR 1

#print axioms band91_window4_actual_carry1858
end RectangularH3.LowDeficit.BAND
