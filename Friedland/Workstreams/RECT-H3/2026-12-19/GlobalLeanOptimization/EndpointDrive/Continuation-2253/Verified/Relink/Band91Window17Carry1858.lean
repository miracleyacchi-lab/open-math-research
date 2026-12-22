import Band91Window17CActual1858
import BandW17Kernel1858
import Band91LastFreshStep1858
import Band91BlockSystemR41858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def band91W17Post1858 (_ : Fin 91) : Matrix (Fin 35) (Fin 8) (ZMod 1009) :=
  band91LastFreshPost1858 (band91W17Fresh1858 1) 1 band91W17Slot1858 BandW17Norm1858Kernel

theorem band91_window17_actual_carry1858
    (z : Band91Coeff1858) (hz : Band91CoeffSystem1858 z)
    (hold : bandCarry1818 z 37 38 band91W16Post1858) :
    bandCarry1818 z 39 40 band91W17Post1858 := by
  obtain ⟨u,hu,huz⟩ := hold
  have hOld : band91W17OldReader1858.mulVec u = z 37 := by
    rw [band91W17OldReader1858Actual]
    exact hu 37 (by decide) (by decide)
  let v : Fin 2 → Fin 11 → ZMod 1009 := fun j f =>
    z (band91W17Pick1858 j) (arm0Index1818 (.inr f))
  have hR (a : Fin 2) : (band91W17Fresh1858 a).mulVec (v a) = z (band91W17Pick1858 a) := by
    fin_cases a
    · exact arm38_kernel_reconstruct1818 (z 38) (hz.1 38)
    · exact arm39_kernel_reconstruct1818 (z 39) (hz.1 39)
  have hV : band91W17V1858.mulVec (bandJoin1818 u v ∘ band91W17Slot1858.symm) =
      fun i => ∑ k : Fin 91, raw91seed1.coordZ bandW17Donor1858FastLabel k * z k i := by
    funext i
    have e : (band91W17V1858.mulVec (bandJoin1818 u v ∘ band91W17Slot1858.symm)) i =
        (band91V1858 band91W17OldReader1858 band91W17Fresh1858 band91W17OldWeight1858 band91W17Weight1858).mulVec (bandJoin1818 u v) i :=
      band91W17Slot1858.symm.sum_comp (fun j => band91V1858 band91W17OldReader1858 band91W17Fresh1858 band91W17OldWeight1858 band91W17Weight1858 i j * bandJoin1818 u v j)
    rw [e,band91V_mulVec1858,hOld,
      band91_contiguous_support_sum1858 (p:=2) (lo:=38) (by decide) bandW17Donor1858FastLabel 37
        (by decide) z band91W17Support1858 i,band91W17OldWeightRead1858]
    apply congrArg (fun q : ZMod 1009 => band91W17OldWeight1858 * z 37 i + q)
    apply Finset.sum_congr rfl
    intro a _
    rw [hR a]
    exact congrArg (fun q : ZMod 1009 => q * (z (band91W17Pick1858 a)) i) (band91W17WeightRead1858 a).symm
  have hC : BandW17Norm1858C.mulVec (bandJoin1818 u v ∘ band91W17Slot1858.symm) = 0 := by
    rw [← band91W17CPhysical1858,← Matrix.mulVec_mulVec,hV]
    exact hz.2 17
  refine band91_last_fresh_step1858 z 38 40 39 u v band91W17Fresh1858 1
    BandW17Norm1858C BandW17Norm1858Kernel band91W17Slot1858 (fun f => BandW17Norm1858Ix (.inr f)) BandW17Kernel1858Reconstruct huz ?_ ?_ hC
  · intro i hlo hhi
    let a : Fin 2 := ⟨i.val-38,by omega⟩
    have hk : band91W17Pick1858 a = i := by
      apply Fin.ext
      change 38+(i.val-38)=i.val
      omega
    exact ⟨a,(hR a).trans (congrArg z hk)⟩
  · intro i hlo hhi
    have hk : i = 39 := Fin.ext (by omega)
    subst i
    exact hR 1

#print axioms band91_window17_actual_carry1858
end RectangularH3.LowDeficit.BAND
