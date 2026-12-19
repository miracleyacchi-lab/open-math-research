import CoreFanMotionBudget283
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.Basic

/-! Differentiate containment of the actual support path in the actual
flag chart. The coefficients of a support vector are read with the
fixed left inverse of the flag frame, not chosen as independent
velocities. The derivative in the quotient kills the frame itself. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix Filter
open scoped BigOperators Topology
noncomputable section
variable {I J Q A : Type} [Fintype I] [Fintype J]

theorem fan_matrix_entry_deriv355
    (X : ℂ → Matrix Q I ℂ) (Y : ℂ → Matrix I A ℂ)
    (dx : Matrix Q I ℂ) (dy : Matrix I A ℂ)
    (hx : ∀ i j, HasDerivAt (fun t => X t i j) (dx i j) 0)
    (hy : ∀ i j, HasDerivAt (fun t => Y t i j) (dy i j) 0)
    (i : Q) (j : A) :
    HasDerivAt (fun t => (X t * Y t) i j) ((dx * Y 0 + X 0 * dy) i j) 0 := by
  simpa only [Matrix.mul_apply,Matrix.add_apply,Finset.sum_add_distrib] using
    (HasDerivAt.fun_sum (u:=Finset.univ) (fun l _ => (hx i l).fun_mul (hy l j)))

theorem fan_flag_arc_compat355 [DecidableEq J]
    (F : ℂ → Matrix I J ℂ) (P : ℂ → Matrix I A ℂ)
    (dF : Matrix I J ℂ) (dP : Matrix I A ℂ)
    (L : Matrix J I ℂ) (π : Matrix Q I ℂ)
    (hL : ∀ᶠ t in 𝓝 (0:ℂ), L * F t = 1)
    (hP : ∀ᶠ t in 𝓝 (0:ℂ), ∃ C : Matrix J A ℂ, P t = F t * C)
    (hπ : π * F 0 = 0)
    (hdF : ∀ i j, HasDerivAt (fun t => F t i j) (dF i j) 0)
    (hdP : ∀ i j, HasDerivAt (fun t => P t i j) (dP i j) 0) :
    π * dP = (π * dF) * (L * P 0) := by
  have hEq : ∀ᶠ t in 𝓝 (0:ℂ), π * P t = (π * F t) * (L * P t) := by
    filter_upwards [hL,hP] with t hLt ⟨C,hCt⟩
    rw [hCt, ← Matrix.mul_assoc L, hLt, Matrix.one_mul, Matrix.mul_assoc]
  have hπP (i : Q) (j : A) : HasDerivAt (fun t => (π * P t) i j) ((π * dP) i j) 0 := by
    simpa only [Matrix.zero_mul,zero_add] using
      (fan_matrix_entry_deriv355 (fun _ => π) P 0 dP
        (fun i j => hasDerivAt_const (0:ℂ) (π i j)) hdP i j)
  have hπF (i : Q) (j : J) : HasDerivAt (fun t => (π * F t) i j) ((π * dF) i j) 0 := by
    simpa only [Matrix.zero_mul,zero_add] using
      (fan_matrix_entry_deriv355 (fun _ => π) F 0 dF
        (fun i j => hasDerivAt_const (0:ℂ) (π i j)) hdF i j)
  have hLP (i : J) (j : A) : HasDerivAt (fun t => (L * P t) i j) ((L * dP) i j) 0 := by
    simpa only [Matrix.zero_mul,zero_add] using
      (fan_matrix_entry_deriv355 (fun _ => L) P 0 dP
        (fun i j => hasDerivAt_const (0:ℂ) (L i j)) hdP i j)
  ext i j
  have h := fan_matrix_entry_deriv355 (fun t => π * F t) (fun t => L * P t)
    (π * dF) (L * dP) hπF hLP i j
  have h₀ := h.congr_of_eventuallyEq (hEq.mono (fun _ he => congrFun (congrFun he i) j))
  simpa only [hπ,Matrix.zero_mul,add_zero] using (hπP i j).unique h₀

#print axioms fan_flag_arc_compat355
end
end RectangularH3.FortyEight.SmallWide
