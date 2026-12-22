import Band91Window24CActual1858
import BandW24Kernel1858
import Band91LastFreshStep1858
import Band91BlockSystemR41858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def band91W24Post1858 (_ : Fin 91) : Matrix (Fin 35) (Fin 5) (ZMod 1009) :=
  band91LastFreshPost1858 (band91W24Fresh1858 1) 1 band91W24Slot1858 BandW24Norm1858Kernel

theorem band91_window24_actual_carry1858
    (z : Band91Coeff1858) (hz : Band91CoeffSystem1858 z)
    (hold : bandCarry1818 z 52 53 band91W23Post1858) :
    bandCarry1818 z 54 55 band91W24Post1858 := by
  obtain ⟨u,hu,huz⟩ := hold
  have hOld : band91W24OldReader1858.mulVec u = z 52 := by
    rw [band91W24OldReader1858Actual]
    exact hu 52 (by decide) (by decide)
  let v : Fin 2 → Fin 11 → ZMod 1009 := fun j f =>
    z (band91W24Pick1858 j) (arm0Index1818 (.inr f))
  have hR (a : Fin 2) : (band91W24Fresh1858 a).mulVec (v a) = z (band91W24Pick1858 a) := by
    fin_cases a
    · exact arm53_kernel_reconstruct1818 (z 53) (hz.1 53)
    · exact arm54_kernel_reconstruct1818 (z 54) (hz.1 54)
  have hV : band91W24V1858.mulVec (bandJoin1818 u v ∘ band91W24Slot1858.symm) =
      fun i => ∑ k : Fin 91, raw91seed1.coordZ bandW24Donor1858FastLabel k * z k i := by
    funext i
    have e : (band91W24V1858.mulVec (bandJoin1818 u v ∘ band91W24Slot1858.symm)) i =
        (band91V1858 band91W24OldReader1858 band91W24Fresh1858 band91W24OldWeight1858 band91W24Weight1858).mulVec (bandJoin1818 u v) i :=
      band91W24Slot1858.symm.sum_comp (fun j => band91V1858 band91W24OldReader1858 band91W24Fresh1858 band91W24OldWeight1858 band91W24Weight1858 i j * bandJoin1818 u v j)
    rw [e,band91V_mulVec1858,hOld,
      band91_contiguous_support_sum1858 (p:=2) (lo:=53) (by decide) bandW24Donor1858FastLabel 52
        (by decide) z band91W24Support1858 i,band91W24OldWeightRead1858]
    apply congrArg (fun q : ZMod 1009 => band91W24OldWeight1858 * z 52 i + q)
    apply Finset.sum_congr rfl
    intro a _
    rw [hR a]
    exact congrArg (fun q : ZMod 1009 => q * (z (band91W24Pick1858 a)) i) (band91W24WeightRead1858 a).symm
  have hC : BandW24Norm1858C.mulVec (bandJoin1818 u v ∘ band91W24Slot1858.symm) = 0 := by
    rw [← band91W24CPhysical1858,← Matrix.mulVec_mulVec,hV]
    exact hz.2 24
  refine band91_last_fresh_step1858 z 53 55 54 u v band91W24Fresh1858 1
    BandW24Norm1858C BandW24Norm1858Kernel band91W24Slot1858 (fun f => BandW24Norm1858Ix (.inr f)) BandW24Kernel1858Reconstruct huz ?_ ?_ hC
  · intro i hlo hhi
    let a : Fin 2 := ⟨i.val-53,by omega⟩
    have hk : band91W24Pick1858 a = i := by
      apply Fin.ext
      change 53+(i.val-53)=i.val
      omega
    exact ⟨a,(hR a).trans (congrArg z hk)⟩
  · intro i hlo hhi
    have hk : i = 54 := Fin.ext (by omega)
    subst i
    exact hR 1

#print axioms band91_window24_actual_carry1858
end RectangularH3.LowDeficit.BAND
