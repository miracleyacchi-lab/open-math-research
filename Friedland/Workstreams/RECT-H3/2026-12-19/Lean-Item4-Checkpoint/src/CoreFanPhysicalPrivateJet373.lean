import CoreFanPrivateBasis344
import CoreFanFlagArcCompat355

/-! Restore the complete private columns in the *derivative* of the
mixed physical record, not only on a polynomial guard. The normalized
graph direction and the actual private basis direction form the fixed
direct splitting. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap
open scoped Matrix
noncomputable section
variable {H I O : Type} [Fintype I] [Fintype O]
  [DecidableEq I] [DecidableEq O]

omit [DecidableEq I] in
theorem physical_private_split373
    (F : FanPrivate344 H O I) (L : H → Matrix I O ℂ)
    (Y : FanPrivate344 H O I) :
    (fanPrivateProject344 F L Y) + (fun i => F i * (L i * Y i)) = Y := by
  ext i o j
  change (((1-F i*L i) * Y i) + F i * (L i * Y i) : Matrix O I ℂ) o j = _
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,sub_add_cancel]

omit [DecidableEq I] in
/-- The only differential input is the roster's intrinsic graph and
scalar tangent. The full private derivative is obtained by appending
the actual invertible row-basis motion, not by an extra rank premise. -/
theorem physical_private_mixed_deriv_onto373
    {T S : Type*} [AddCommGroup T] [Module ℂ T] [AddCommGroup S] [Module ℂ S]
    (F : FanPrivate344 H O I) (L : H → Matrix I O ℂ)
    (J : T →ₗ[ℂ] (S × LinearMap.range (fanPrivateProject344 F L)))
    (hJ : Function.Surjective J) :
    ∀ Y : S × FanPrivate344 H O I, ∃ (t : T) (B : H → Matrix I I ℂ),
      ((J t).1, (J t).2.val + fun i => F i * B i) = Y := by
  rintro ⟨s,A⟩
  let z : LinearMap.range (fanPrivateProject344 F L) :=
    ⟨fanPrivateProject344 F L A,⟨A,rfl⟩⟩
  obtain ⟨t,ht⟩ := hJ (s,z)
  refine ⟨t,fun i => L i * A i,?_⟩
  rw [ht]
  exact Prod.ext rfl (physical_private_split373 F L A)

omit [Fintype O] [DecidableEq O] in
/-- This basis correction is the actual jet of the record's physical
source parametrization, multiplying each row by I+t B. -/
theorem physical_private_chart_jet373
    (A : ℂ → FanPrivate344 H O I)
    (F dA : FanPrivate344 H O I) (B : H → Matrix I I ℂ)
    (hF : A 0 = F)
    (hdA : ∀ i o j, HasDerivAt (fun t => A t i o j) (dA i o j) 0) :
    ∀ i o j,
      HasDerivAt (fun t : ℂ => (A t i * (1 + t • B i) : Matrix O I ℂ) o j)
        ((dA i + F i * B i : Matrix O I ℂ) o j) 0 := by
  intro i o j
  have hdB (s t : I) :
      HasDerivAt (fun a : ℂ => (1 + a • B i : Matrix I I ℂ) s t) (B i s t) 0 := by
    simp only [Matrix.add_apply, Matrix.smul_apply,smul_eq_mul]
    simpa only [one_mul] using
      (((hasDerivAt_id' (0:ℂ)).mul_const (B i s t)).const_add ((1 : Matrix I I ℂ) s t))
  have h := fan_matrix_entry_deriv355 (fun t => A t i) (fun t : ℂ => 1+t • B i)
    (dA i) (B i) (hdA i) hdB o j
  simpa [hF] using h

#print axioms physical_private_mixed_deriv_onto373
#print axioms physical_private_chart_jet373
end
end RectangularH3.FortyEight.SmallWide
