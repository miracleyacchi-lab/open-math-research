import WidthEvenRay1225
import PencilWideGate
import Mathlib.Tactic.Linarith
namespace RectangularH3.WidthStep
open RectangularH3
open scoped Nat

private theorem odd_seam_width_base1225 (h : ℕ) (hh : 4≤h) :
    GridSpan (2*h+1) (2*h+1) (4*h) (expected (2*h+1) (2*h+1) (4*h)) := by
  let r:=2*h*h+2*h+1
  have hr : expected (2*h+1) (2*h+1) (4*h)=r := by
    change (2*h+1)*(2*h+1)*(4*h) ⌈/⌉ ((2*h+1)+(2*h+1)+4*h-2)=r
    rw [show (2*h+1)+(2*h+1)+4*h-2=8*h by omega,
      ceil_eq_iff (by omega : 0<8*h) (by dsimp[r];omega)]
    have hR : r-1=2*h*h+2*h := by dsimp[r]
    rw [hR]
    dsimp only[r]
    constructor <;> nlinarith
  rw [hr]
  apply ShortPencil.Wide.grid_gate
  apply ShortPencil.Wide.gate_iff.mpr
  refine ⟨le_rfl,by omega,by omega,h+1,by omega,by omega,?_,?_⟩
  · rw [show 4*h/2=2*h by omega]
    dsimp[r]
    nlinarith
  · unfold L
    rw [show 2*h+1+(2*h+1)-2=4*h by omega]
    dsimp[r]
    nlinarith

/-- The a=b odd seam is a certified existing pencil witness. The accepted
physical width induction advances it to every odd b, without using the
a=7 historical seam proofs or assuming their residual classification. -/
theorem grid_odd_seam_width1225 {a b : ℕ} (ha : 9≤a) (hab : a≤b)
    (hao : a%2=1) (hbo : b%2=1) : GridSpan a b (L a b) (expected a b (L a b)) := by
  let h:=a/2
  let n:=(b-a)/2
  have hh : 4≤h := by dsimp[h];omega
  have hA : a=2*h+1 := by dsimp[h];omega
  have hB : b=a+2*n := by dsimp[n];omega
  have hBase : GridSpan a a (a+(a-2)) (expected a a (a+(a-2))) := by
    rw [hA,show 2*h+1+(2*h+1-2)=4*h by omega]
    exact odd_seam_width_base1225 h hh
  have hK : a*((a-2)^2-(a-2)^2)<a+a+(a+(a-2))-2 := by
    rw [Nat.sub_self,Nat.mul_zero]
    omega
  have hRay := width_even_stable_ray1225 (a:=a) (b:=a) (d:=a-2)
    (by omega) le_rfl le_rfl (by omega) hK hBase n
  rw [←hB,show b+(a-2)=L a b by unfold L;omega] at hRay
  exact hRay

#print axioms grid_odd_seam_width1225
end RectangularH3.WidthStep
