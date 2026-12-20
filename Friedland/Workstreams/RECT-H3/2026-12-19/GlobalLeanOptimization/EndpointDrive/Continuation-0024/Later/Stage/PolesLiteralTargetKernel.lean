import PolesLiteralFullRows0004
import Mathlib.Tactic.LinearCombination

namespace RectangularH3.FiveCorePoles
open Matrix
open scoped BigOperators
variable {K : Type*} [Field K]

def polesTargetPivot (p : Fin 3 → K) : Fin 6 → K :=
  ![(p 1+p 2-p 0)/2,(p 1-p 2+p 0)/2,p 0,0,0,0]

def polesTargetTail (p : Fin 3 → K) : Fin 6 → K := ![0,0,0,p 0,p 1,p 2]

def polesTargetFree (b : Fin 6 → K) : Fin 3 → K := ![b 3,b 4,b 5]

def polesRawTarget (f : Fin 3 → K) (x : (Fin 6 → K) × K) : Fin 3 → K :=
  polesFirstSix.mulVec x.1 + x.2 • f

def polesTargetKernelLift (f p : Fin 3 → K) (s : K) : (Fin 6 → K) × K :=
  (polesTargetTail p - polesTargetPivot (polesFirstSix.mulVec (polesTargetTail p) + s • f),s)

variable [CharZero K]

theorem poles_target_pivot_right (p : Fin 3 → K) :
    polesFirstSix.mulVec (polesTargetPivot p) = p := by
  funext i
  fin_cases i <;>
    simp [polesFirstSix,polesTargetPivot,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring

theorem poles_target_kernel_lift_zero (f p : Fin 3 → K) (s : K) :
    polesRawTarget f (polesTargetKernelLift f p s) = 0 := by
  simp [polesRawTarget,polesTargetKernelLift,Matrix.mulVec_sub,poles_target_pivot_right]

theorem poles_target_kernel_lift_complete (f : Fin 3 → K) (x : (Fin 6 → K) × K)
    (hx : polesRawTarget f x = 0) :
    polesTargetKernelLift f (polesTargetFree x.1) x.2 = x := by
  rcases x with ⟨b,s⟩
  have he (i : Fin 3) : ((polesFirstSix : Matrix (Fin 3) (Fin 6) K).mulVec b) i +
      s * f i = 0 := by
    simpa [polesRawTarget] using congrFun hx i
  refine Prod.ext ?_ rfl
  funext i
  have h0 := he 0
  have h1 := he 1
  have h2 := he 2
  fin_cases i <;>
    simp [polesTargetKernelLift,polesTargetTail,polesTargetPivot,polesTargetFree,
      polesFirstSix,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] at h0 h1 h2 ⊢ <;>
    first | rfl | linear_combination -h0 | linear_combination h0 | linear_combination (h0-h1-h2)/2 |
      linear_combination -(h0+h1-h2)/2

/-- Four actual target-factor coordinates, each seventh-normalized.
The tail readback is 0,e₀,e₁,e₂, so the four factors are independent
and give exactly the kernel in every literal target column. -/
def polesTargetNormalized (f : Fin 3 → K) (k : Option (Fin 3)) :
    (Fin 6 → K) × K :=
  polesTargetKernelLift f (k.elim 0 polesAxis) 1

theorem poles_target_normalized_zero (f : Fin 3 → K) (k : Option (Fin 3)) :
    polesRawTarget f (polesTargetNormalized f k) = 0 :=
  poles_target_kernel_lift_zero _ _ _

omit [CharZero K] in
theorem poles_target_lift_free (f p : Fin 3 → K) (s : K) :
    polesTargetFree (polesTargetKernelLift f p s).1 = p := by
  funext i
  fin_cases i <;> simp [polesTargetFree,polesTargetKernelLift,polesTargetTail,polesTargetPivot]

#print axioms poles_target_kernel_lift_complete
#print axioms poles_target_normalized_zero
#print axioms poles_target_lift_free
end RectangularH3.FiveCorePoles
