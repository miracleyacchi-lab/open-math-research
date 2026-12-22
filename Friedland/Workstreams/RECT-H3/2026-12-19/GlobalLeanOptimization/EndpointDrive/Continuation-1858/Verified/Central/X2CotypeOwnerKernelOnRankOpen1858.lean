import X2CotypeOwnerAssignment1444
import X2CotypeForcedNativeKernel1444
import X2NativeKernelFrame0203
import X2CotypeNativeRankDim1858

namespace RectangularH3.X2
open Matrix
open LinearMap Submodule Module

variable {K B T Z A D U E H V₁ V₂ V₃ N V : Type*} [Field K]
  [Fintype B] [Fintype T] [DecidableEq B] [DecidableEq T] [Fintype A]
  [Fintype V₁] [Fintype V₂] [Fintype V₃] [Fintype N]

local notation "F" => (B ⊕ T)
local notation "Slot" => CotypeOwnerSlot1444 B T Z A D U E H V₁ V₂ V₃

/-- Recovers the prescribed original native W exactly as a kernel on this
same cofactor chart. No external kernel identity is assumed. The source determinant and actual cotype cardinals force the
required intersection dimension; no kernel equality is assumed. -/
theorem x2_cotype_owner_kernel_rank_open1858 (t : Slot → K) (star : T)
    (e : F ≃ A ⊕ (D ⊕ U) ⊕ E)
    (Next : Matrix N V₁ K) (Out : Matrix N V₂ K) (Own : Matrix N V₃ K)
    (P : (N → K) →ₗ[K] (V → K))
    (hN : LinearMap.range Next.mulVecLin ≤ LinearMap.ker P)
    (hSdet : (cotypeOwnerSource1444 t star e).det ≠ 0)
    (hDim : finrank K Own.mulVecLin.range = Fintype.card F)
    (hPair : Own.mulVecLin.range ⊔ P.ker = ⊤)
    (hHead : Fintype.card A = Fintype.card F + finrank K P.ker - Fintype.card N) :
    let M := cotypeOwnerFrame1444 t star e Next Out Own
    let W := Submodule.span K (Set.range fun j : A => fun i : B => t (.w i j))
    Function.Injective M.mulVec →
    LinearMap.range M.mulVecLin ≤ Own.mulVecLin.range →
    (P.comp M.mulVecLin).ker = W.map nativeBasicLift0203 := by
  intro M W hM hR
  let S := cotypeOwnerSource1444 t star e
  let Target := (cotypeTarget1419 Next Out Own (fun i j => t (.nxtCoef i j))
    (fun i j => t (.outCoef i j)) (fun i j => t (.ownCoef i j))).submatrix _root_.id e
  have hT (i : A) : Target.col (e.symm (.inl i)) ∈ LinearMap.ker P := by
    have he : Target.col (e.symm (.inl i)) =
        Next.mulVec (fun j => t (.nxtCoef j i)) := by
      funext k
      change (cotypeTarget1419 Next Out Own _ _ _) k (e (e.symm (.inl i))) = _
      rw [e.apply_symm_apply]
      rfl
    rw [he]
    exact hN ⟨_,rfl⟩
  have hS (i : A) : S.col (e.symm (.inl i)) =
      nativeBasicLift0203 (fun j : B => t (.w j i)) := by
    funext j
    change (cotypeFullOutSource1444 _ _ _ _ _) j (e (e.symm (.inl i))) = _
    rw [e.apply_symm_apply]
    rfl
  have hw : Submodule.span K (Set.range fun i : A => S.col (e.symm (.inl i))) =
      W.map nativeBasicLift0203 := by
    simp only [hS,W,Submodule.map_span]
    apply congrArg (Submodule.span K)
    ext z
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨_,⟨j,rfl⟩,rfl⟩
    · rintro ⟨_,⟨j,rfl⟩,rfl⟩
      exact ⟨j,rfl⟩
  let i : A ↪ F := ⟨e.symm ∘ Sum.inl,e.symm.injective.comp Sum.inl_injective⟩
  have hD := x2_cotype_native_rank_dim1858 S M Own.mulVecLin.range P.ker
    i hSdet hM hR hDim hPair hHead
  have hQ := x2_cotype_forced_native_kernel1444 S Target (LinearMap.ker P) i hT hD hM
  have hE : (P.comp M.mulVecLin).ker = ((LinearMap.ker P).mkQ.comp M.mulVecLin).ker := by
    ext v
    change P (M.mulVec v) = 0 ↔ (LinearMap.ker P).mkQ (M.mulVec v) = 0
    exact (Submodule.Quotient.mk_eq_zero (LinearMap.ker P)).symm
  rw [hE]
  exact hQ.trans hw

#print axioms x2_cotype_owner_kernel_rank_open1858
end RectangularH3.X2
