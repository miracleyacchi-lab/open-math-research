import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring

/-! Exact G49A §1.1 coefficient argument used by the original SIX_ONE §2
normalized test. No independent arbitrary derivative row is assumed. -/
namespace RectangularH3.FirstAxes.SixOne
open scoped BigOperators

section
variable {F : Type*} [Field F] {I : Type*} [Fintype I]

def moment (w t : I → F) (P : ℕ → I → F) (s j : ℕ) : F :=
  ∑ i, w i * t i^j * P s i

/-- The monic polynomial-part recurrence advances the extracted index until
the prescribed marker. The low-degree error is killed by the same w. -/
theorem extraction_moment
    (w t : I → F) (P : ℕ → I → F) (a : ℕ) (hPzero : ∀ i, P 0 i=1)
    (err : ℕ → F)
    (hP : ∀ s i, t i * P s i = P (s+1) i - err (s+1))
    (hw : ∀ s, (∑ i, w i * P s i) = if s=a then 1 else 0) :
    ∀ j : ℕ, j≤a → ∀ s, moment w t P s j = if s+j=a then 1 else 0 := by
  intro j
  induction j with
  | zero =>
    intro _ s
    simpa [moment] using hw s
  | succ j hIH =>
    intro hj s
    have hj' : j≤a := by omega
    have hz : moment w t P 0 j = 0 := by
      rw [hIH hj' 0, if_neg (by omega)]
    have hc : (∑ i, w i*t i^j)=0 := by
      simpa [moment,hPzero] using hz
    unfold moment
    calc
      _ = ∑ i, (w i*t i^j*P (s+1) i - w i*t i^j*err (s+1)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [pow_succ]
        calc
          _ = (w i*t i^j)*(t i * P s i) := by ring
          _ = _ := by rw [hP]; ring
      _ = moment w t P (s+1) j - (∑ i, w i*t i^j)*err (s+1) := by
        rw [Finset.sum_sub_distrib, Finset.sum_mul, moment]
      _ = _ := by
        rw [hc, zero_mul, sub_zero, hIH hj' (s+1)]
        rw [show s+1+j=s+(j+1) by omega]

def completedPowerDD (n : ℕ) (x y : F) : F :=
  ∑ j ∈ Finset.range n, x^j * y^(n-1-j)

/-- The expression is the genuine off-diagonal divided difference. -/
theorem completedPowerDD_off {n : ℕ} {x y : F} (h : x≠y) :
    completedPowerDD n x y = (x^n-y^n)/(x-y) := by
  apply (eq_div_iff (sub_ne_zero.mpr h)).2
  exact geom_sum₂_mul x y n

/-- At the diagonal the same expression is the ordinary-completed coefficient.
In particular this is only an addition of an ordinary column. -/
theorem completedPowerDD_diag (n : ℕ) (x : F) :
    completedPowerDD n x x = (n : F)*x^(n-1) := by
  unfold completedPowerDD
  have h (j : ℕ) (hj : j ∈ Finset.range n) : x^j*x^(n-1-j) = x^(n-1) := by
    rw [← pow_add]
    congr 1
    have := Finset.mem_range.mp hj
    omega
  rw [Finset.sum_congr rfl h]
  simp [nsmul_eq_mul]

/-- The literal derivative of the paper at one marked evaluation equals the
coefficient-window formula for the normalized blocks. -/
theorem completed_bin_window
    {m n a : ℕ} (w t : I → F) (P : ℕ → I → F)
    (hPzero : ∀ i, P 0 i=1) (err : ℕ → F)
    (hP : ∀ s i, t i * P s i = P (s+1) i - err (s+1))
    (hw : ∀ s, (∑ i, w i * P s i) = if s=a then 1 else 0)
    (ha : a<m) (hn : n≤a+1) (c : ℕ → F) (x : F) :
    ∑ i, w i * completedPowerDD n (t i) x *
      (∑ s ∈ Finset.range m, c s * P s i) =
      ∑ j ∈ Finset.range n, x^(n-1-j)*c (a-j) := by
  classical
  have hsum (j : ℕ) (hj : j ∈ Finset.range n) :
      (∑ i, w i*t i^j * (∑ s ∈ Finset.range m, c s*P s i)) = c (a-j) := by
    have hlt := Finset.mem_range.mp hj
    have hja : j≤a := by omega
    have hh (i : I) :
        w i*t i^j * (∑ s ∈ Finset.range m, c s*P s i) =
          ∑ s ∈ Finset.range m, c s*(w i*t i^j*P s i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (by intro s _; ring)
    simp_rw [hh]
    rw [Finset.sum_comm]
    have hmoment (s : ℕ) : (∑ i, w i * t i^j * P s i) =
      if s+j=a then 1 else 0 := extraction_moment w t P a hPzero err hP hw j hja s
    simp_rw [← Finset.mul_sum, hmoment]
    have he (s : ℕ) : (s+j=a) = (s=a-j) := propext (by omega)
    simp_rw [he, mul_ite, mul_one, mul_zero]
    simp [Finset.sum_ite_eq', Finset.mem_range.mpr (show a-j<m by omega)]
  unfold completedPowerDD
  have expand_i (i : I) :
      w i * (∑ j ∈ Finset.range n, t i^j * x^(n-1-j)) *
        (∑ s ∈ Finset.range m, c s * P s i) =
      ∑ j ∈ Finset.range n, x^(n-1-j) *
        (w i*t i^j*(∑ s ∈ Finset.range m, c s * P s i)) := by
    have hex : w i * (∑ j ∈ Finset.range n, t i^j * x^(n-1-j)) =
        ∑ j ∈ Finset.range n, w i * (t i^j * x^(n-1-j)) := Finset.mul_sum _ _ _
    rw [hex, Finset.sum_mul]
    exact Finset.sum_congr rfl (by intro j _; ring)
  simp_rw [expand_i]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← Finset.mul_sum, hsum j hj]

end

#print axioms extraction_moment
#print axioms completedPowerDD_off
#print axioms completedPowerDD_diag
#print axioms completed_bin_window
end RectangularH3.FirstAxes.SixOne
