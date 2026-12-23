import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace RectangularH3.Four.S1
open scoped BigOperators

def moment (t : ℂ) : Fin 4 → ℂ := ![1,t,t^2,t^3]
def quad (t z : ℂ) : Fin 4 → ℂ := ![t*z,-(t+z),1,0]
def cubic (t : ℂ) : Fin 4 → ℂ := ![0,0,-t,1]
def dot (x F : Fin 4 → ℂ) : ℂ := ∑ i,x i*F i

theorem quad_dot (a b : ℂ) (F : Fin 4 → ℂ) :
    dot (quad a b) F = a*b*F 0-(a+b)*F 1+F 2 := by
  simp [dot,quad,Fin.sum_univ_four]
  ring

theorem cubic_dot (a : ℂ) (F : Fin 4 → ℂ) :
    dot (cubic a) F = -a*F 2+F 3 := by
  simp [dot,cubic,Fin.sum_univ_four]

theorem dot_sub_left (x y F : Fin 4 → ℂ) :
    dot (fun i => x i-y i) F=dot x F-dot y F := by
  simp [dot,sub_mul,Finset.sum_sub_distrib]

theorem dot_sub_right (x F G : Fin 4 → ℂ) :
    dot x (fun i => F i-G i)=dot x F-dot x G := by
  simp [dot,mul_sub,Finset.sum_sub_distrib]

theorem dot_scale_right (x F : Fin 4 → ℂ) (v : ℂ) :
    dot x (fun i => v*F i)=v*dot x F := by
  simp [dot,Finset.mul_sum,mul_left_comm]

theorem dot_scale_left (x F : Fin 4 → ℂ) (v : ℂ) :
    dot (fun i => v*x i) F=v*dot x F := by
  simp [dot,Finset.mul_sum,mul_assoc]

theorem quad_moment (a b t : ℂ) :
    dot (quad a b) (moment t)=(t-a)*(t-b) := by
  rw [quad_dot]
  simp [moment]
  ring

theorem cubic_moment (a t : ℂ) :
    dot (cubic a) (moment t)=(t-a)*t^2 := by
  rw [cubic_dot]
  simp [moment]
  ring

/-- The three actual group equations cut out exactly one moment line.
No choice of a kernel basis or dimension argument is needed. -/
theorem moment_line_of_three0933 {a t b : ℂ} (hne : b≠a)
    (F : Fin 4 → ℂ)
    (h0 : dot (quad t b) F=0) (h1 : dot (cubic t) F=0)
    (h2 : dot (fun i => quad a t i-cubic t i) F=0) :
    F=fun i => F 0*moment t i := by
  rw [dot_sub_left,h1,sub_zero] at h2
  rw [quad_dot] at h0 h2
  rw [cubic_dot] at h1
  have hmul : (b-a)*(t*F 0-F 1)=0 := by
    linear_combination h0-h2
  have hf := (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)
  have hf1 : F 1=t*F 0 := (sub_eq_zero.mp hf).symm
  have hf2 : F 2=t^2*F 0 := by
    rw [hf1] at h0
    linear_combination h0
  have hf3 : F 3=t^3*F 0 := by
    rw [hf2] at h1
    linear_combination h1
  funext i
  fin_cases i <;> simp [moment,hf1,hf2,hf3] <;> ring

#print axioms moment_line_of_three0933
end RectangularH3.Four.S1
