import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
namespace RectangularH3.SharedSpine

theorem schubert_frame_chart_count {E H L r s k : Nat}
    (hrH : r ≤ H) (hrL : r ≤ L) (hE : E+r = H+L+s) :
    H*(E-H) + k*(r*(H-r)+(L-r)*(E-L)+L*L) + k*r*s = H*(E-H) + k*E*L := by
  let h := H-r
  let l := L-r
  have hH : H=r+h := by dsimp [h]; omega
  have hL : L=r+l := by dsimp [l]; omega
  have he : E=r+h+l+s := by omega
  have hEL : E-L=h+s := by omega
  have hHr : H-r=h := rfl
  have hLr : L-r=l := rfl
  rw [hEL,hHr,hLr,hH,hL,he]
  ring

theorem schubert_frame_chart_lt {E H L r s k : Nat}
    (hrH : r ≤ H) (hrL : r ≤ L) (hE : E+r = H+L+s)
    (hv : H*(E-H) < k*r*s) :
    H*(E-H) + k*(r*(H-r)+(L-r)*(E-L)+L*L) < k*E*L := by
  have he := schubert_frame_chart_count (k:=k) hrH hrL hE
  rw [Nat.mul_assoc] at he hv
  omega
#print axioms schubert_frame_chart_lt
end RectangularH3.SharedSpine
