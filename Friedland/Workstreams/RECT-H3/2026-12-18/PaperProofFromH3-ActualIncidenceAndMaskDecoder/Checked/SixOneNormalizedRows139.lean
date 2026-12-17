import SixOneNormalizedLocal139
import SixOneCommonRow131

/-! Literal cancellation in the two full projected targets and the precise
ordinary-row diagonal completion in the partial target. -/
namespace RectangularH3.FirstAxes.SixOne
open scoped BigOperators Matrix
noncomputable section
variable {F : Type*} [Field F] {p K : ℕ}

def actualCoefficient (t w : Fin p → F) (i j : Fin p) : F :=
  if j=i then 0 else w j/(t j-t i)

def fullCoefficient (t w : Fin p → F) (i : Fin p) : Fin p → F :=
  fun j => actualCoefficient t w i j*(t j-t i)

def partialOff (t w : Fin p → F) (power : ℕ) (Y : Fin p → Fin K → F)
    (i : Fin p) (k : Fin K) : F :=
  ∑ j,actualCoefficient t w i j*(t j^power-t i^power)*Y j k

theorem fullCoefficient_erase (t w : Fin p → F) (ht : Function.Injective t) (i : Fin p) :
    fullCoefficient t w i=w-w i • Pi.single i 1 := by
  funext j
  by_cases h : j=i
  · subst j
    simp [fullCoefficient,actualCoefficient,smul_eq_mul]
  · simp [fullCoefficient,actualCoefficient,h,
      div_mul_cancel₀ _ (sub_ne_zero.mpr (ht.ne h))]

theorem actual_partial_completion (t w : Fin p → F) (ht : Function.Injective t)
    (power : ℕ) (Y : Fin p → Fin K → F) (i : Fin p) (k : Fin K) :
    partialOff t w power Y i k + w i*((power:F)*t i^(power-1))*Y i k =
      derivativeY t w power Y i k := by
  classical
  let a (j : Fin p) := actualCoefficient t w i j*(t j^power-t i^power)*Y j k
  let b (j : Fin p) := w j*completedPowerDD power (t j) (t i)*Y j k
  have he (j : Fin p) : a j + (if j=i then w i*((power:F)*t i^(power-1))*Y i k else 0)=b j := by
    by_cases h : j=i
    · subst j
      simp [a,b,actualCoefficient,completedPowerDD_diag]
    · have hh := completedPowerDD_off (n := power) (ht.ne h)
      rw [if_neg h,add_zero]
      simp only [a,b,actualCoefficient,if_neg h,hh,div_eq_mul_inv]
      ring
  change (∑ j,a j)+w i*((power:F)*t i^(power-1))*Y i k=∑ j,b j
  have hdiag : (∑ j : Fin p,if j=i then w i*((power:F)*t i^(power-1))*Y i k else 0) =
      w i*((power:F)*t i^(power-1))*Y i k := by simp
  rw [← hdiag, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => he j

variable {W₀ W₁ : Type*} [AddCommGroup W₀] [Module F W₀] [AddCommGroup W₁] [Module F W₁]

theorem normalized_rows_exact (P : (Fin p → F) →ₗ[F] W₀)
    (Q : (Fin p → F) →ₗ[F] W₁) (t w : Fin p → F)
    (ht : Function.Injective t) (hp : P w=0) (hq : Q w=0)
    (power : ℕ) (Y : Fin p → Fin K → F) (i : Fin p) :
    P (fullCoefficient t w i) + w i • P (Pi.single i 1)=0 ∧
    Q (fullCoefficient t w i) + w i • Q (Pi.single i 1)=0 ∧
    ∀ k, partialOff t w power Y i k + w i*((power:F)*t i^(power-1))*Y i k =
      derivativeY t w power Y i k := by
  refine ⟨?_,?_,actual_partial_completion t w ht power Y i⟩
  · rw [fullCoefficient_erase t w ht i,map_sub,map_smul,hp,zero_sub,neg_add_cancel]
  · rw [fullCoefficient_erase t w ht i,map_sub,map_smul,hq,zero_sub,neg_add_cancel]

#print axioms fullCoefficient_erase
#print axioms actual_partial_completion
#print axioms normalized_rows_exact
end
end RectangularH3.FirstAxes.SixOne
