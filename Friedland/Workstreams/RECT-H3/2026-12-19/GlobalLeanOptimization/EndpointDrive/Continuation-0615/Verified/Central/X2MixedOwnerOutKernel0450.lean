import X2MixedNativeOrbit0338
import X2CotypeOwnerAssignment1444
import X2CotypeForcedNativeKernel1444
import X2NativeKernelFrame0203
import X2CotypeNativeRankDim1858

namespace RectangularH3.X2
open Matrix
open LinearMap Submodule Module

variable {K B T Z A D U E H V₁ V₂ V₃ N V : Type*} [Field K]
  [Fintype B] [Fintype T] [DecidableEq B] [DecidableEq T] [Fintype A]
  [Fintype D] [Fintype U] [Fintype V₁] [Fintype V₂] [Fintype V₃] [Fintype N]

local notation "F" => (B ⊕ T)
local notation "Slot" => CotypeOwnerSlot1444 B T Z A D U E H V₁ V₂ V₃

/-- Actual full outgoing kernel in the unchanged mixed cofactor frame.
The chosen source's marked and complementary out columns supply all
the dimension of this kernel. No separate physical plane is chosen. -/
theorem x2_mixed_owner_out_kernel0450 (t : Slot → K) (star : Option T)
    (e : F ≃ A ⊕ (D ⊕ U) ⊕ E)
    (Next : Matrix N V₁ K) (Out : Matrix N V₂ K) (Own : Matrix N V₃ K)
    (P : (N → K) →ₗ[K] (V → K))
    (hO : LinearMap.range Out.mulVecLin ≤ LinearMap.ker P)
    (hSdet : (x2MixedOwnerSource0338 t star e).det ≠ 0)
    (hDim : finrank K Own.mulVecLin.range = Fintype.card F)
    (hPair : Own.mulVecLin.range ⊔ P.ker = ⊤)
    (hHead : Fintype.card (D ⊕ U) = Fintype.card F + finrank K P.ker - Fintype.card N) :
    let M := cotypeMixedOwnerFrame2253 t star e Next Out Own
    let S := x2MixedOwnerSource0338 t star e
    let i : (D⊕U) ↪ F := ⟨fun j => e.symm (.inr (.inl j)),
      e.symm.injective.comp (Sum.inr_injective.comp Sum.inl_injective)⟩
    Function.Injective M.mulVec →
    LinearMap.range M.mulVecLin ≤ Own.mulVecLin.range →
    (P.comp M.mulVecLin).ker = Submodule.span K (Set.range fun j : D⊕U => S.col (i j)) := by
  intro M S i hM hR
  let Target := (cotypeTarget1419 Next Out Own (fun i j => t (.nxtCoef i j))
    (fun i j => t (.outCoef i j)) (fun i j => t (.ownCoef i j))).submatrix _root_.id e
  have hT (j : D⊕U) : Target.col (i j) ∈ LinearMap.ker P := by
    have he : Target.col (i j) = Out.mulVec (fun k => t (.outCoef k j)) := by
      funext k
      change (cotypeTarget1419 Next Out Own _ _ _) k (e (e.symm (.inr (.inl j)))) = _
      rw [e.apply_symm_apply]
      rfl
    rw [he]
    exact hO ⟨_,rfl⟩
  have hD := x2_cotype_native_rank_dim1858 S M Own.mulVecLin.range P.ker
    i hSdet hM hR hDim hPair hHead
  have hQ := x2_cotype_forced_native_kernel1444 S Target (LinearMap.ker P) i hT hD hM
  have hE : (P.comp M.mulVecLin).ker = ((LinearMap.ker P).mkQ.comp M.mulVecLin).ker := by
    ext v
    change P (M.mulVec v) = 0 ↔ (LinearMap.ker P).mkQ (M.mulVec v) = 0
    exact (Submodule.Quotient.mk_eq_zero (LinearMap.ker P)).symm
  rw [hE]
  exact hQ

#print axioms x2_mixed_owner_out_kernel0450
end RectangularH3.X2
