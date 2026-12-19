import CoreFanCert42W200Prep288HP
import CoreFanCert42W200Prep288HF
import CoreFanCert42W200Prep288HU
import CoreFanCert42W200Prep288HJ0
import CoreFanCert42W200Prep288HJ1
import CoreFanCert42W200Prep288HFL

namespace RectangularH3.FortyEight.SmallWide.Certificate42W200
open Matrix RectangularH3.SmallWide.RepChart153
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
theorem preconditions248 :
    (pivotLeft D e).det ≠ 0 ∧
    D*F = 0 ∧
    Function.Surjective U.mulVec ∧
    Function.Injective J.mulVec ∧
    U*J = 0 ∧
    Function.Injective F.mulVec := by
  have hpR : pivotLeft D e * DR = 1 := prepHP288
  have hp : (pivotLeft D e).det ≠ 0 := by
    have hu := Matrix.mulVec_surjective_iff_isUnit.mp
      (Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨DR,hpR⟩)
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  have hF : D*F = 0 := prepHF288
  have hU : Function.Surjective U.mulVec :=
    Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨UR,prepHU288⟩
  have hJ0 : U*J = 0 := prepHJ0288
  have hJ1 : JL*J = 1 := prepHJ1288
  have hJ : Function.Injective J.mulVec := by
    intro u v eq
    have hh := congrArg JL.mulVec eq
    simpa only [Matrix.mulVec_mulVec,hJ1,Matrix.one_mulVec] using hh
  have hFL : FL*F = 1 := prepHFL288
  have hFI : Function.Injective F.mulVec := by
    intro u v eq
    have hh := congrArg FL.mulVec eq
    simpa only [Matrix.mulVec_mulVec,hFL,Matrix.one_mulVec] using hh
  exact ⟨hp,hF,hU,hJ,hJ0,hFI⟩

#print axioms preconditions248

end RectangularH3.FortyEight.SmallWide.Certificate42W200
