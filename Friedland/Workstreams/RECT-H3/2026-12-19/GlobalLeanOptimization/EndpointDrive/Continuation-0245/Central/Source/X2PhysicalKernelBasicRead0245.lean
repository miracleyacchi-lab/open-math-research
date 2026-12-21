import X2PhysicalKernelBasis0245
import X2NormalizedPivotNumerator0203
import X2NativeKernelFrame0203

namespace RectangularH3.X2
open MvPolynomial
noncomputable section
variable {K B E N I₀ C σ : Type*} [Field K]
variable [Fintype B] [Fintype E] [Fintype N]
variable [DecidableEq B] [DecidableEq E] [DecidableEq N]

def basicKernelPoly0245 (F : Matrix N (B⊕E) (Poly0203 σ K)) (p : N ↪ B⊕E) :
    NativeFree0245 p → B → Poly0203 σ K :=
  fun l b => physicalKernelNumerator0203 F p (.inl b) l

/-- Actual f:P_next Y in original coordinate order, not a mere equivalent
rank. Reading its physically-basic-supported kernel in the canonical pivot
basis yields the exact coefficient frame required by native relabeling. -/
theorem basic_kernel_native_read0245
    (D : LiteralDonor0134 K B E I₀ C) (Pnext : (I₀→K) →ₗ[K] (N→K))
    (F : Matrix N (B⊕E) (Poly0203 σ K)) (p : N ↪ B⊕E) (x : σ→K)
    (hF : (F.map (eval x)).mulVecLin = Pnext.comp (nativeFullY0203 D))
    (hd : (((F.map (eval x)).submatrix id p).det) ≠ 0)
    (hs : ∀ v ∈ LinearMap.ker (Pnext.comp (nativeFullY0203 D)), ∀ e, v (.inr e)=0) :
    LinearMap.ker (Pnext.comp (nativeFullY0203 D)) =
      (Submodule.span K (Set.range (fun l b => eval x (basicKernelPoly0245 F p l b)))).map
        nativeBasicLift0203 := by
  classical
  let A := F.map (eval x)
  let C := physicalKernelFree0245 A p
  have hK : LinearMap.range C.mulVecLin = LinearMap.ker (Pnext.comp (nativeFullY0203 D)) :=
    (physical_kernel_free_basis0245 A p hd).1.trans (congrArg LinearMap.ker hF)
  rw [← hK, Matrix.range_mulVecLin,Submodule.map_span]
  congr 1
  ext v
  constructor
  · rintro ⟨l,rfl⟩
    refine ⟨_,⟨l,rfl⟩,?_⟩
    funext a
    cases a with
    | inl b =>
      have h := congrArg (fun M : Matrix (B⊕E) (B⊕E) K => M (.inl b) l.val)
        (physical_kernel_numerator_eval0203 F p x)
      exact h
    | inr e =>
      have hv : C.col l ∈ LinearMap.ker (Pnext.comp (nativeFullY0203 D)) := by
        rw [← hK,Matrix.range_mulVecLin]
        exact Submodule.subset_span ⟨l,rfl⟩
      exact (hs _ hv e).symm
  · rintro ⟨_,⟨l,rfl⟩,rfl⟩
    refine ⟨l,?_⟩
    funext a
    cases a with
    | inl b =>
      have h := congrArg (fun M : Matrix (B⊕E) (B⊕E) K => M (.inl b) l.val)
        (physical_kernel_numerator_eval0203 F p x)
      exact h.symm
    | inr e =>
      have hv : C.col l ∈ LinearMap.ker (Pnext.comp (nativeFullY0203 D)) := by
        rw [← hK,Matrix.range_mulVecLin]
        exact Submodule.subset_span ⟨l,rfl⟩
      exact hs _ hv e

#print axioms basic_kernel_native_read0245
end
end RectangularH3.X2
