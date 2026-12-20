import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

namespace RectangularH3.FiveCorePoles.Cotangent
open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {U V W Z : Type*}
variable [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
variable [AddCommGroup W] [Module ℂ W] [AddCommGroup Z] [Module ℂ Z]

/-- The original joined quotient on a rank-one product: Y₀-component
and scalar-reserve component are supplied together at the same x. -/
def reserveProductImage
    (F : I → U →ₗ[ℂ] W) (C : I → V →ₗ[ℂ] W) (Psi : I → V →ₗ[ℂ] Z)
    (x : I → ℂ) (y₀ : U) (ys : V) : W × Z :=
  ((∑ i, x i • F i y₀) + ∑ i, x i • C i ys, ∑ i, x i • Psi i ys)

private theorem sum_spare_row (F : I → U →ₗ[ℂ] W) (j : I) (x₀ : I → ℂ) (v : U) :
    (∑ i, ((Pi.single j (1:ℂ) : I → ℂ) + x₀) i • F i v) =
      F j v + ∑ i, x₀ i • F i v := by
  change (∑ i, ((Pi.single j (1:ℂ) : I → ℂ) i + x₀ i) • F i v) = _
  simp only [add_smul,Finset.sum_add_distrib,Pi.single_apply,ite_smul,one_smul,zero_smul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]

/-- The original reserve correction is a genuine rank-one kernel
product, with the three actual private slots on the SAME spare row.
This is the exact physical equation consumed after the common-leading
slot prescription in HIGHER/THIRD. -/
theorem three_slot_exact_scalar_lift
    {S : Type*} [Fintype S]
    (F : I → U →ₗ[ℂ] W) (C : I → V →ₗ[ℂ] W) (Psi : I → V →ₗ[ℂ] Z)
    (j : I) (x₀ : I → ℂ) (y : V) (own : S → I)
    (v : S → U) (scale : ℂ)
    (hslot : ∀ l, F j (v l) = scale • F (own l) (v l))
    (hscalar : (∑ i, ((Pi.single j (1:ℂ) : I → ℂ) + x₀) i • Psi i y) = 0)
    (hload : (∑ l, (scale • F (own l) (v l) + ∑ i, x₀ i • F i (v l))) =
      ∑ i, ((Pi.single j (1:ℂ) : I → ℂ) + x₀) i • C i y) :
    reserveProductImage F C Psi ((Pi.single j (1:ℂ) : I → ℂ) + x₀)
      (-(∑ l, v l)) y = 0 := by
  let x := (Pi.single j (1:ℂ) : I → ℂ) + x₀
  apply Prod.ext
  · change (∑ i, x i • F i (-(∑ l, v l))) + (∑ i, x i • C i y) = 0
    simp only [map_neg,smul_neg,Finset.sum_neg_distrib]
    have hh : (∑ i, x i • F i (∑ l, v l)) =
        ∑ l, (scale • F (own l) (v l) + ∑ i, x₀ i • F i (v l)) := by
      calc
        (∑ i, x i • F i (∑ l, v l)) = ∑ i, ∑ l, x i • F i (v l) := by
          simp only [map_sum,Finset.smul_sum]
        _ = ∑ l, ∑ i, x i • F i (v l) := Finset.sum_comm
        _ = ∑ l, (scale • F (own l) (v l) + ∑ i, x₀ i • F i (v l)) := by
          apply Finset.sum_congr rfl
          intro l _
          rw [sum_spare_row,hslot]
    change -(∑ i, x i • F i (∑ l, v l)) + (∑ i, x i • C i y) = 0
    rw [hh,hload,neg_add_cancel]
  · exact hscalar

/-- The kernel increments on the spare column-slots are themselves
rank-one products on the original factors. -/
theorem three_slot_exact_core_increment
    (F : I → U →ₗ[ℂ] W) (C : I → V →ₗ[ℂ] W) (Psi : I → V →ₗ[ℂ] Z)
    (j i : I) (v : U) (scale : ℂ)
    (h : F j v = scale • F i v) :
    reserveProductImage F C Psi
      ((Pi.single j (1:ℂ) : I → ℂ) - scale • Pi.single i (1:ℂ)) v 0 = 0 := by
  let x : I → ℂ := Pi.single j (1:ℂ) - scale • Pi.single i (1:ℂ)
  apply Prod.ext
  · change (∑ k, ((Pi.single j (1:ℂ) : I → ℂ) k -
      scale * (Pi.single i (1:ℂ) : I → ℂ) k) • F k v) +
      (∑ k, x k • C k 0) = 0
    simp only [map_zero,smul_zero,Finset.sum_const_zero,add_zero,sub_smul,
      Finset.sum_sub_distrib,Pi.single_apply,ite_smul,one_smul,zero_smul,
      mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    rw [h,sub_self]
  · change (∑ k, x k • Psi k 0) = 0
    simp

#print axioms three_slot_exact_scalar_lift
#print axioms three_slot_exact_core_increment
end RectangularH3.FiveCorePoles.Cotangent
