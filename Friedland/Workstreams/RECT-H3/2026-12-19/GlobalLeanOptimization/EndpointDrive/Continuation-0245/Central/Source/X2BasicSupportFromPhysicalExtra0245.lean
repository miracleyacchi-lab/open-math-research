import X2NativeKernelFrame0203
import Mathlib.Data.Matrix.ColumnRowPartitioned

namespace RectangularH3.X2
open Module
variable {K B E I₀ N J : Type*} [Field K] [Fintype B] [Fintype E]

/-- Read the full original owner compression in the actual native label
decomposition. In particular, basic-span quotient sends the extra labels
without a new matrix of freely chosen columns. -/
theorem native_full_y_sum_labels0245 (D : LiteralDonor0134 K B E I₀ J)
    (w : B⊕E→K) :
    nativeFullY0203 D w =
      (∑ l : B, w (.inl l) • D.y (.inl l)) +
      ∑ e : E, w (.inr e) • D.y (.inr e) := by
  funext r
  change (∑ l : B⊕E,D.y l r*w l) = _
  simp only [Fintype.sum_sum_type,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]

theorem native_basic_support_of_extra_independent0245
    (D : LiteralDonor0134 K B E I₀ J) (P : (I₀→K) →ₗ[K] (N→K))
    (hExtra :
      let U := Submodule.span K (Set.range (fun b : B => P (D.y (.inl b))))
      Function.Injective (Fintype.linearCombination K (fun e : E => U.mkQ (P (D.y (.inr e)))))) :
    ∀ v ∈ LinearMap.ker (P.comp (nativeFullY0203 D)), ∀ e, v (.inr e)=0 := by
  let U := Submodule.span K (Set.range (fun b : B => P (D.y (.inl b))))
  intro v hv
  have he : P (nativeFullY0203 D v)=0 := hv
  have he' : U.mkQ (P (nativeFullY0203 D v))=0 := by rw [he,map_zero]
  rw [native_full_y_sum_labels0245 D] at he'
  simp only [map_add,map_sum,map_smul] at he'
  have hz (b : B) : U.mkQ (P (D.y (.inl b)))=0 :=
    (Submodule.Quotient.mk_eq_zero U).mpr (Submodule.subset_span ⟨b,rfl⟩)
  simp only [hz,smul_zero,Finset.sum_const_zero,zero_add] at he'
  have hv0 : (fun e : E => v (.inr e)) = (0 : E→K) :=
    hExtra (by simpa [Fintype.linearCombination_apply] using he')
  exact fun e => congrFun hv0 e

#print axioms native_full_y_sum_labels0245
#print axioms native_basic_support_of_extra_independent0245
end RectangularH3.X2
