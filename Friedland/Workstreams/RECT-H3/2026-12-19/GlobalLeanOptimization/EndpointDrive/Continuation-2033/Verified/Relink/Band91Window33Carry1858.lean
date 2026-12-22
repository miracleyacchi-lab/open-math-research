import Band91Window33CActual1858
import BandW33Kernel1858
import Band91LastFreshStep1858
import Band91BlockSystemR41858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def band91W33Post1858 (_ : Fin 91) : Matrix (Fin 35) (Fin 9) (ZMod 1009) :=
  band91LastFreshPost1858 (band91W33Fresh1858 2) 2 band91W33Slot1858 BandW33Norm1858Kernel

theorem band91_window33_actual_carry1858
    (z : Band91Coeff1858) (hz : Band91CoeffSystem1858 z)
    (outside : ∀ k : Fin 91, k.val / 24 ≠ 3 → z k = 0) :
    bandCarry1818 z 74 75 band91W33Post1858 := by
  let u : Fin 0 → ZMod 1009 := 0
  have huz : u = 0 → ∀ i : Fin 91, i.val < 72 → z i = 0 := by
    intro _ i hi
    exact outside i (by omega)
  have hOld : band91W33OldReader1858.mulVec u = z 0 := by
    rw [huz rfl 0 (by decide)]; simp only [u,Matrix.mulVec_zero]
  let v : Fin 3 → Fin 11 → ZMod 1009 := fun j f =>
    z (band91W33Pick1858 j) (arm0Index1818 (.inr f))
  have hR (a : Fin 3) : (band91W33Fresh1858 a).mulVec (v a) = z (band91W33Pick1858 a) := by
    fin_cases a
    · exact arm72_kernel_reconstruct1818 (z 72) (hz.1 72)
    · exact arm73_kernel_reconstruct1818 (z 73) (hz.1 73)
    · exact arm74_kernel_reconstruct1818 (z 74) (hz.1 74)
  have hV : band91W33V1858.mulVec (bandJoin1818 u v ∘ band91W33Slot1858.symm) =
      fun i => ∑ k : Fin 91, raw91seed1.coordZ bandW33Donor1858FastLabel k * z k i := by
    funext i
    have e : (band91W33V1858.mulVec (bandJoin1818 u v ∘ band91W33Slot1858.symm)) i =
        (band91V1858 band91W33OldReader1858 band91W33Fresh1858 band91W33OldWeight1858 band91W33Weight1858).mulVec (bandJoin1818 u v) i :=
      band91W33Slot1858.symm.sum_comp (fun j => band91V1858 band91W33OldReader1858 band91W33Fresh1858 band91W33OldWeight1858 band91W33Weight1858 i j * bandJoin1818 u v j)
    rw [e,band91V_mulVec1858,hOld,
      band91_contiguous_support_sum1858 (p:=3) (lo:=72) (by decide) bandW33Donor1858FastLabel 0
        (by decide) z band91W33Support1858 i,band91W33OldWeightRead1858]
    apply congrArg (fun q : ZMod 1009 => band91W33OldWeight1858 * z 0 i + q)
    apply Finset.sum_congr rfl
    intro a _
    rw [hR a]
    exact congrArg (fun q : ZMod 1009 => q * (z (band91W33Pick1858 a)) i) (band91W33WeightRead1858 a).symm
  have hC : BandW33Norm1858C.mulVec (bandJoin1818 u v ∘ band91W33Slot1858.symm) = 0 := by
    rw [← band91W33CPhysical1858,← Matrix.mulVec_mulVec,hV]
    exact hz.2 33
  refine band91_last_fresh_step1858 z 72 75 74 u v band91W33Fresh1858 2
    BandW33Norm1858C BandW33Norm1858Kernel band91W33Slot1858 (fun f => BandW33Norm1858Ix (.inr f)) BandW33Kernel1858Reconstruct huz ?_ ?_ hC
  · intro i hlo hhi
    let a : Fin 3 := ⟨i.val-72,by omega⟩
    have hk : band91W33Pick1858 a = i := by
      apply Fin.ext
      change 72+(i.val-72)=i.val
      omega
    exact ⟨a,(hR a).trans (congrArg z hk)⟩
  · intro i hlo hhi
    have hk : i = 74 := Fin.ext (by omega)
    subst i
    exact hR 2

#print axioms band91_window33_actual_carry1858
end RectangularH3.LowDeficit.BAND
