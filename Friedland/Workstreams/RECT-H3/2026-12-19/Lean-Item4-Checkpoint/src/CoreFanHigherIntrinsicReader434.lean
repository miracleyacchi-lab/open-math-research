import CoreFanHigherIntrinsicFrame431
import CoreFanHigherIntrinsicGuard379

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap MvPolynomial
noncomputable section
variable {H O I κ : Type} [Fintype O] [DecidableEq O] [Fintype I] [DecidableEq I]

def higherIntrinsicUnflat434 : (H × O × I→ℂ) →ₗ[ℂ] FanPrivate344 H O I where
  toFun x i q j := x (i,q,j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def higherIntrinsicReader434 (F : FanPrivate344 H O I) (P : H → Matrix I O ℂ)
    (E : range (fanPrivateProject344 F P) ≃ₗ[ℂ] (κ→ℂ)) :
    (H × O × I→ℂ) →ₗ[ℂ] (κ→ℂ) :=
  E.toLinearMap.comp ((fanPrivateProject344 F P).rangeRestrict.comp higherIntrinsicUnflat434)

theorem higherIntrinsicReader_exact434 (F : FanPrivate344 H O I) (P : H → Matrix I O ℂ)
    (E : range (fanPrivateProject344 F P) ≃ₗ[ℂ] (κ→ℂ))
    (hP : ∀ i, P i*F i=1) (g : range (fanPrivateProject344 F P)) :
    higherIntrinsicReader434 F P E (fun ij => g.val ij.1 ij.2.1 ij.2.2) = E g := by
  unfold higherIntrinsicReader434
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe]
  apply congrArg E
  apply Subtype.ext
  funext i
  change (1-F i*P i)*g.val i=g.val i
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,higherIntrinsicShift431 F P hP g,
    Matrix.mul_zero,sub_zero]

#print axioms higherIntrinsicReader_exact434
end
end RectangularH3.FortyEight.SmallWide
