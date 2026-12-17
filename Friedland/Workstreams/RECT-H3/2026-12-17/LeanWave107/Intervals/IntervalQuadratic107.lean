import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace RectangularH3.EarlyTransport46
namespace ExactIntegerInterval107

/-- Integer quadratic numerical obligation used in a stride-two width
plateau. The vertex option is evaluated on the integer lattice. -/
def q (A B C x : ℤ) : ℤ := A*x*x+B*x+C

theorem endpoints_of_concave {A B C l u x : ℤ}
    (hA : A≤0) (hl : l≤x) (hu : x≤u)
    (hql : 0≤q A B C l) (hqu : 0≤q A B C u) :
    0≤q A B C x := by
  by_cases he : l=u
  · rw [show x=l by omega]
    exact hql
  have hn : 0≤(u-x)*q A B C l+(x-l)*q A B C u :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hu) hql) (mul_nonneg (sub_nonneg.mpr hl) hqu)
  have hp : 0≤(-A)*((x-l)*(u-x)) := mul_nonneg (by omega) (mul_nonneg (by omega) (by omega))
  have hh : (u-l)*q A B C x =
      (u-x)*q A B C l+(x-l)*q A B C u+(u-l)*((-A)*((x-l)*(u-x))) := by unfold q; ring
  have hu' : 0<u-l := by omega
  have h : 0≤(u-l)*q A B C x := by rw [hh]; exact add_nonneg hn (mul_nonneg hu'.le hp)
  exact nonneg_of_mul_nonneg_right h hu'

theorem left_of_increasing {A B C l x : ℤ}
    (hA : 0≤A) (hx : l≤x) (hSlope : 0≤A*(2*l)+B)
    (hql : 0≤q A B C l) : 0≤q A B C x := by
  have h : 0≤A*(x-l) := mul_nonneg hA (by omega)
  have hs : 0≤A*(x+l)+B := by nlinarith only [h,hSlope]
  have he : q A B C x=q A B C l+(x-l)*(A*(x+l)+B) := by unfold q; ring
  rw [he]
  exact add_nonneg hql (mul_nonneg (by omega) hs)

theorem right_of_decreasing {A B C u x : ℤ}
    (hA : 0≤A) (hx : x≤u) (hSlope : A*(2*u)+B≤0)
    (hqu : 0≤q A B C u) : 0≤q A B C x := by
  have h : 0≤A*(u-x) := mul_nonneg hA (by omega)
  have hs : A*(x+u)+B≤0 := by nlinarith only [h,hSlope]
  have he : q A B C x=q A B C u+(x-u)*(A*(x+u)+B) := by unfold q; ring
  rw [he]
  exact add_nonneg hqu (mul_nonneg_of_nonpos_of_nonpos (by omega) hs)

/-- One evaluation at an integer minimizer replaces all width checks for
a convex quadratic, including a half-integer real vertex (tie allowed). -/
theorem integer_vertex {A B C k x : ℤ} (hA : 0≤A)
    (hL : A*(2*k-1)+B≤0) (hR : 0≤A*(2*k+1)+B)
    (hq : 0≤q A B C k) : 0≤q A B C x := by
  have he : q A B C x=q A B C k+(x-k)*(A*(x+k)+B) := by unfold q; ring
  rw [he]
  apply add_nonneg hq
  rcases lt_trichotomy x k with hx|rfl|hx
  · have h : 0≤A*(k-1-x) := mul_nonneg hA (by omega)
    have hs : A*(x+k)+B≤0 := by nlinarith only [h,hL]
    exact mul_nonneg_of_nonpos_of_nonpos (by omega) hs
  · simp
  · have h : 0≤A*(x-k-1) := mul_nonneg hA (by omega)
    have hs : 0≤A*(x+k)+B := by nlinarith only [h,hR]
    exact mul_nonneg (by omega) hs

#print axioms endpoints_of_concave
#print axioms left_of_increasing
#print axioms right_of_decreasing
#print axioms integer_vertex
end ExactIntegerInterval107
end RectangularH3.EarlyTransport46
