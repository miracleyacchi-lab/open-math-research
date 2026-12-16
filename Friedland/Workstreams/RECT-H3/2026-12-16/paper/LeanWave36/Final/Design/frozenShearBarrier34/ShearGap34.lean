import Lean.Elab.Tactic.Omega
import Lean.Meta.Tactic.AC.Main
import Lean.Elab.Tactic.RCases

/-! A general obstruction to the *uniform triple quota* route, not to H3.
On every strict format (a,b,2b) with a≥4 and b≥(a-1)(a-2), even an
idealized lossless three-plane shape fails its two simultaneous inequalities. -/
namespace RectangularH3.PencilBudget31

theorem quota_gap {a b r : Nat} (ha : 4≤a) (hw : (a-1)*(a-2)≤b)
    (hr : r*((a+b-2)+2*b) < a*b*(2*b)+((a+b-2)+2*b)) :
    a≤b ∧ a+b-2<2*b ∧ 2*b<(a-1)*(b-1) ∧ 3*r<2*(a*b) ∧
    ∀ q : Nat, (2*b)*q≤3*r → 3*r+q*(a+b-2)<3*(a*b) := by
  have hx := Nat.mul_le_mul (show 3≤a-1 by omega) (show 2≤a-2 by omega)
  have hy := Nat.mul_le_mul_left (a-1) (show 2≤a-2 by omega)
  have hab : a≤b := by omega
  have hu := Nat.mul_le_mul_right (b-1) (show 3≤a-1 by omega)
  let D := (a+b-2)+2*b
  have hd : D=(a-2)+3*b := by unfold D;omega
  have bound : 3*r < 2*(a*b) := by
    have h := Nat.mul_le_mul_right b (show 8≤a*(a-2) from Nat.mul_le_mul ha (show 2≤a-2 by omega))
    have hc : a*(a-2)*b=a*b*(a-2) := by ac_rfl
    have he : 2*(a*b)*D = 2*(a*b*(a-2))+3*(a*b*(2*b)) := by
      rw [hd,Nat.mul_add]
      ac_rfl
    by_cases ht : 3*r < 2*(a*b)
    · exact ht
    have hl := Nat.mul_le_mul_right D (show 2*(a*b)≤3*r by omega)
    rw [he,Nat.mul_assoc 3 r D] at hl
    change r*D<a*b*(2*b)+D at hr
    omega
  refine ⟨hab,by omega,by omega,bound,?_⟩
  intro q hq
  have hqa : q≤a-1 := by
    by_cases ht : q≤a-1
    · exact ht
    have hh := Nat.mul_le_mul_left (2*b) (show a≤q by omega)
    rw [show 2*b*a=2*(a*b) by ac_rfl] at hh
    omega
  have hl := Nat.mul_le_mul_right (a+b-2) hqa
  have e : (a-1)*(a+b-2)+b=(a-1)*(a-2)+a*b := by
    rw [show a+b-2=(a-2)+b by omega,Nat.mul_add,Nat.add_assoc,
        show (a-1)*b+b=a*b by rw [←Nat.succ_mul,show (a-1).succ=a by omega]]
  omega

#print axioms quota_gap
end RectangularH3.PencilBudget31
