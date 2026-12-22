import Band91Window19CActual1858
import BandW19Kernel1858
import Band91LastFreshStep1858
import Band91BlockSystemR41858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def band91W19Post1858 (_ : Fin 91) : Matrix (Fin 35) (Fin 4) (ZMod 1009) :=
  band91LastFreshPost1858 (band91W19Fresh1858 1) 1 band91W19Slot1858 BandW19Norm1858Kernel

theorem band91_window19_actual_carry1858
    (z : Band91Coeff1858) (hz : Band91CoeffSystem1858 z)
    (hold : bandCarry1818 z 41 42 band91W18Post1858) :
    bandCarry1818 z 43 44 band91W19Post1858 := by
  obtain ⟨u,hu,huz⟩ := hold
  have hOld : band91W19OldReader1858.mulVec u = z 41 := by
    rw [band91W19OldReader1858Actual]
    exact hu 41 (by decide) (by decide)
  let v : Fin 2 → Fin 11 → ZMod 1009 := fun j f =>
    z (band91W19Pick1858 j) (arm0Index1818 (.inr f))
  have hR (a : Fin 2) : (band91W19Fresh1858 a).mulVec (v a) = z (band91W19Pick1858 a) := by
    fin_cases a
    · exact arm42_kernel_reconstruct1818 (z 42) (hz.1 42)
    · exact arm43_kernel_reconstruct1818 (z 43) (hz.1 43)
  have hV : band91W19V1858.mulVec (bandJoin1818 u v ∘ band91W19Slot1858.symm) =
      fun i => ∑ k : Fin 91, raw91seed1.coordZ bandW19Donor1858FastLabel k * z k i := by
    funext i
    have e : (band91W19V1858.mulVec (bandJoin1818 u v ∘ band91W19Slot1858.symm)) i =
        (band91V1858 band91W19OldReader1858 band91W19Fresh1858 band91W19OldWeight1858 band91W19Weight1858).mulVec (bandJoin1818 u v) i :=
      band91W19Slot1858.symm.sum_comp (fun j => band91V1858 band91W19OldReader1858 band91W19Fresh1858 band91W19OldWeight1858 band91W19Weight1858 i j * bandJoin1818 u v j)
    rw [e,band91V_mulVec1858,hOld,
      band91_contiguous_support_sum1858 (p:=2) (lo:=42) (by decide) bandW19Donor1858FastLabel 41
        (by decide) z band91W19Support1858 i,band91W19OldWeightRead1858]
    apply congrArg (fun q : ZMod 1009 => band91W19OldWeight1858 * z 41 i + q)
    apply Finset.sum_congr rfl
    intro a _
    rw [hR a]
    exact congrArg (fun q : ZMod 1009 => q * (z (band91W19Pick1858 a)) i) (band91W19WeightRead1858 a).symm
  have hC : BandW19Norm1858C.mulVec (bandJoin1818 u v ∘ band91W19Slot1858.symm) = 0 := by
    rw [← band91W19CPhysical1858,← Matrix.mulVec_mulVec,hV]
    exact hz.2 19
  refine band91_last_fresh_step1858 z 42 44 43 u v band91W19Fresh1858 1
    BandW19Norm1858C BandW19Norm1858Kernel band91W19Slot1858 (fun f => BandW19Norm1858Ix (.inr f)) BandW19Kernel1858Reconstruct huz ?_ ?_ hC
  · intro i hlo hhi
    let a : Fin 2 := ⟨i.val-42,by omega⟩
    have hk : band91W19Pick1858 a = i := by
      apply Fin.ext
      change 42+(i.val-42)=i.val
      omega
    exact ⟨a,(hR a).trans (congrArg z hk)⟩
  · intro i hlo hhi
    have hk : i = 43 := Fin.ext (by omega)
    subst i
    exact hR 1

#print axioms band91_window19_actual_carry1858
end RectangularH3.LowDeficit.BAND
