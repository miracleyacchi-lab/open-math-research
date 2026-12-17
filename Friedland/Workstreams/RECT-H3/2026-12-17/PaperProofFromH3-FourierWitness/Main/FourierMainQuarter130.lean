import MainColumnZero129

/-! Explicit mathematical data for the unrestricted main conic branch:
primitive roots, a uniform quarter multiplier, distinct real extra
parameters, and dummy parameters separated from every actual owner. -/
namespace RectangularH3.FortyEight.Fourier.Main
open RectangularH3.StationaryFourier129
noncomputable section

def quarter130 : ℂ := 1/4

def mainExtra130 {p : ℕ} (i : Fin p) : ℂ := ((i.val + 2 : ℕ) : ℂ)

theorem main_roots130 (n : ℕ) [NeZero n] :
    ∃ x : ℂ, x^n=1 ∧ ‖x‖=1 ∧ Function.Injective (fun j : Fin n => x^j.val) := by
  have h := Complex.isPrimitiveRoot_exp n (NeZero.ne n)
  exact ⟨_,h.pow_eq_one,Complex.norm_eq_one_of_pow_eq_one h.pow_eq_one (NeZero.ne n),
    fun i j eq => Fin.ext (h.pow_inj i.isLt j.isLt eq)⟩

theorem quarter_ne_zero130 : quarter130 ≠ 0 := by norm_num [quarter130]
theorem quarter_norm130 : ‖quarter130‖ = (1/4 : ℝ) := by norm_num [quarter130,norm_div]

theorem main_extra_cast_sub130 {p : ℕ} (i : Fin p) :
    mainExtra130 i - 1 = ((i.val + 1 : ℕ) : ℂ) := by
  simp [mainExtra130]
  ring

theorem main_extra_guards130 {p : ℕ} (i : Fin p) :
    mainExtra130 i ≠ 0 ∧ mainExtra130 i ≠ 1 ∧
      ‖quarter130 * mainExtra130 i / (mainExtra130 i - 1)‖ ≤ (1/2 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro he
    change (((i.val + 2 : ℕ) : ℂ)) = 0 at he
    have hz : i.val + 2 = 0 := Nat.cast_eq_zero.mp he
    omega
  · intro h
    have he : mainExtra130 i - 1 = 0 := by rw [h,sub_self]
    rw [main_extra_cast_sub130] at he
    exact (show i.val+1 ≠ 0 by omega) (by exact_mod_cast he)
  · rw [norm_div,norm_mul,quarter_norm130,main_extra_cast_sub130]
    unfold mainExtra130
    rw [Complex.norm_natCast,Complex.norm_natCast]
    push_cast
    have hp : (0 : ℝ) < (i.val : ℝ)+1 := by positivity
    rw [div_le_iff₀ hp]
    have hi : (0 : ℝ) ≤ (i.val : ℝ) := by positivity
    linarith

theorem main_extra_injective130 {p : ℕ} :
    Function.Injective (@mainExtra130 p) := by
  intro i j h
  have hh : i.val + 2 = j.val + 2 := by
    change ((i.val+2 : ℕ):ℂ) = ((j.val+2 : ℕ):ℂ) at h
    exact_mod_cast h
  exact Fin.ext (Nat.add_right_cancel hh)

theorem main_pivot_quarter130 {p q : ℕ} {xi ζ : ℂ}
    (hx : ‖xi‖=1) (hz : ‖ζ‖=1) (i : Fin p) (j : Fin q) :
    pivot xi ζ quarter130 i j ≠ 0 := by
  intro he
  have hnorm : ‖quarter130*ζ^j.val*xi^i.val‖ = (1/4 : ℝ) := by
    simp [norm_pow,quarter_norm130,hx,hz]
  have h : quarter130*ζ^j.val*xi^i.val = 1 := (sub_eq_zero.mp he).symm
  rw [h,norm_one] at hnorm
  norm_num at hnorm

theorem root_not_dummy130 {p : ℕ} {xi : ℂ} (hx : ‖xi‖=1) (i : Fin p) :
    xi^i.val ≠ (2:ℂ) := by
  intro he
  have h := congrArg (fun x : ℂ => ‖x‖) he
  norm_num [norm_pow,hx] at h

theorem extra_not_dummy130 {p : ℕ} (i : Fin p) : mainExtra130 i ≠ -1 := by
  intro he
  have h := congrArg Complex.re he
  simp [mainExtra130] at h
  have hh : (0 : ℝ) ≤ (i.val : ℝ) := by positivity
  linarith

#print axioms main_roots130
#print axioms main_extra_guards130
#print axioms main_pivot_quarter130
#print axioms root_not_dummy130
#print axioms extra_not_dummy130

end
end RectangularH3.FortyEight.Fourier.Main
