import CoreFanFlagArcCompat355
import CoreFanFoldedLow280

/-! The low-contact cross itself moves. Its first-order contribution is
kept alongside the true quotient-record velocity and the actual flag
velocity when differentiating the zero contact equations. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix Filter
open scoped Topology
noncomputable section
variable {D Q : Type} [Fintype D] [Fintype Q] {k m p : ℕ}

theorem fan_low_incidence_derivative357
    (F : ℂ → Matrix Q D ℂ) (cross : Fin k → ℂ → Matrix D (Fin m) ℂ)
    (flag : Fin k → ℂ → Matrix (Fin p) Q ℂ)
    (dF : Matrix Q D ℂ) (dc : Fin k → Matrix D (Fin m) ℂ)
    (dP : Fin k → Matrix (Fin p) Q ℂ)
    (hdF : ∀ i j, HasDerivAt (fun t => F t i j) (dF i j) 0)
    (hdc : ∀ l i j, HasDerivAt (fun t => cross l t i j) (dc l i j) 0)
    (hdP : ∀ l i j, HasDerivAt (fun t => flag l t i j) (dP l i j) 0)
    (hz : ∀ l, ∀ᶠ t in 𝓝 (0:ℂ), flag l t * (F t * cross l t) = 0) :
    ∀ l, flag l 0 * (dF * cross l 0) +
        (flag l 0 * (F 0 * dc l) + dP l * (F 0 * cross l 0)) = 0 := by
  intro l
  ext i j
  have hp := fan_matrix_entry_deriv355 F (cross l) dF (dc l) hdF (hdc l)
  have H := fan_matrix_entry_deriv355 (flag l) (fun t => F t * cross l t) (dP l)
    (dF * cross l 0 + F 0 * dc l) (hdP l) hp i j
  have hZ : (fun t => (flag l t * (F t * cross l t)) i j) =ᶠ[𝓝 (0:ℂ)] fun _ => 0 :=
    (hz l).mono fun _ he => congrFun (congrFun he i) j
  have h := H.unique ((hasDerivAt_const (0:ℂ) (0:ℂ)).congr_of_eventuallyEq hZ)
  rw [Matrix.mul_add,Matrix.add_apply,Matrix.add_apply] at h
  change ((flag l 0 * (dF * cross l 0)) i j) +
    ((flag l 0 * (F 0 * dc l)) i j + (dP l * (F 0 * cross l 0)) i j) = 0
  simpa only [add_assoc,add_left_comm,add_comm] using h

#print axioms fan_low_incidence_derivative357
end
end RectangularH3.FortyEight.SmallWide
