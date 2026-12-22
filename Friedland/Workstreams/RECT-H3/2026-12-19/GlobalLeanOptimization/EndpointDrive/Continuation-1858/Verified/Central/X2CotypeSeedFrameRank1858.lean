import X2CotypeForcedNativeKernel1444
import X2NativeKernelFrame0203

namespace RectangularH3.X2
open Matrix LinearMap Submodule

/-- The literal retained owner is injective because its two known
physical quotient kernels are disjoint. -/
theorem x2_cotype_seed_frame_injective1858 {K F N : Type*} [Field K] [Fintype F]
    (M : Matrix N F K) (Next Out : Submodule K (N → K))
    (W O : Submodule K (F → K))
    (hW : (Next.mkQ.comp M.mulVecLin).ker = W)
    (hO : (Out.mkQ.comp M.mulVecLin).ker = O)
    (hDis : Disjoint W O) : Function.Injective M.mulVec := by
  change Function.Injective M.mulVecLin
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro v hv
  have hv0 : M.mulVecLin v = 0 := LinearMap.mem_ker.mp hv
  have hw : v ∈ W := by
    rw [← hW]
    exact LinearMap.mem_ker.mpr (by rw [LinearMap.comp_apply,hv0,map_zero])
  have ho : v ∈ O := by
    rw [← hO]
    exact LinearMap.mem_ker.mpr (by rw [LinearMap.comp_apply,hv0,map_zero])
  exact hDis.le_bot ⟨hw,ho⟩

#print axioms x2_cotype_seed_frame_injective1858
end RectangularH3.X2
