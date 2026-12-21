import X2PhysicalKernelPivot0203
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace RectangularH3.X2
open MvPolynomial
noncomputable section

variable {K N L σ : Type*} [Field K] [Fintype N] [Fintype L] [DecidableEq N] [DecidableEq L]

abbrev NativeFree0245 (p : N ↪ L) := {l : L // l ∉ Set.range p}

def physicalKernelFree0245 (F : Matrix N L K) (p : N ↪ L) :
    Matrix L (NativeFree0245 p) K :=
  (physicalKernelNumerator0203 F p).submatrix id Subtype.val

private theorem physical_kernel_pivot_zero0245 (F : Matrix N L K) (p : N ↪ L) (n : N) :
    (physicalKernelNumerator0203 F p).col (p n) = 0 := by
  let E : Matrix L N K := actualPivotInsertion0203 p
  let A := F*E
  have hz : (physicalKernelNumerator0203 F p)*E=0 := by
    change (A.det • (1 : Matrix L L K)-(E*A.adjugate)*F)*E=0
    rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_assoc _ F E,
      show F*E=A from rfl,Matrix.mul_assoc,Matrix.adjugate_mul,Matrix.mul_smul,
      Matrix.mul_one,sub_self]
  have he : E.col n=Pi.single (p n) (1:K) := by
    funext l
    simp [E,actualPivotInsertion0203,Matrix.col,Pi.single_apply]
  rw [← Matrix.mulVec_single_one,← he]
  change ((physicalKernelNumerator0203 F p)*E).col n=0
  rw [hz]
  rfl

private theorem native_free_block0245 (F : Matrix N L K) (p : N ↪ L)
    (l m : NativeFree0245 p) :
    physicalKernelFree0245 F p l m = (F.submatrix id p).det * if l=m then 1 else 0 := by
  have hl : ∀ n, (actualPivotInsertion0203 p : Matrix L N K) l n=0 := by
    intro n
    have hne : (l:L)≠p n := fun h => l.2 ⟨n,h.symm⟩
    simp [actualPivotInsertion0203,hne]
  let E : Matrix L N K := actualPivotInsertion0203 p
  let T : Matrix L L K := (E*(F*E).adjugate)*F
  have hzero : T l.val m.val=0 := by
    unfold T
    rw [Matrix.mul_assoc,Matrix.mul_apply]
    simp [E,hl]
  change ((F*E).det • (1 : Matrix L L K) - T) l.val m.val = _
  rw [Matrix.sub_apply,hzero,sub_zero,show F*E=F.submatrix id p from actual_pivot_insertion_readback0203 F p]
  simp [Matrix.one_apply,Subtype.ext_iff]

/-- The fraction-free kernel basis is indexed by the literal complement
of the pivot positions. It is complete and injective on any valid pivot. -/
theorem physical_kernel_free_basis0245 (F : Matrix N L K) (p : N ↪ L)
    (h : (F.submatrix id p).det≠0) :
    LinearMap.range (physicalKernelFree0245 F p).mulVecLin = LinearMap.ker F.mulVecLin ∧
    Function.Injective (physicalKernelFree0245 F p).mulVecLin := by
  classical
  constructor
  · rw [← physical_kernel_numerator_range0203 F p h,Matrix.range_mulVecLin,Matrix.range_mulVecLin]
    apply le_antisymm
    · apply Submodule.span_mono
      rintro _ ⟨l,rfl⟩
      exact ⟨l, rfl⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨l,rfl⟩
      by_cases hl : l ∈ Set.range p
      · obtain ⟨n,rfl⟩ := hl
        rw [physical_kernel_pivot_zero0245]
        exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨⟨l,hl⟩,rfl⟩
  · intro a b hab
    funext l
    have he (c : NativeFree0245 p→K) :
        (physicalKernelFree0245 F p).mulVecLin c l = (F.submatrix id p).det*c l := by
      change ∑ m,physicalKernelFree0245 F p l m * c m = _
      simp only [native_free_block0245,mul_assoc]
      simp
    exact mul_left_cancel₀ h ((he a).symm.trans ((congrFun hab l).trans (he b)))

#print axioms physical_kernel_free_basis0245
end
end RectangularH3.X2
