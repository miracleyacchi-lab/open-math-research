import PencilOddTail
import PencilWideGate
import Plateau

namespace RectangularH3.ShortPencil.Hetero
open scoped Nat

/-- An entire all-odd, long-third-axis family closed by the heterogeneous
construction, outside the three possible even-axis pencil gates. -/
theorem odd_family (k : ℕ) :
    let b := 6*k+7
    let c := 22*k+21
    Strict 7 b c ∧ L 7 b+4<c ∧ ¬ Wide.Certified 7 b c ∧
      GridSpan 7 b c (expected 7 b c) := by
  intro b c
  let n := 11*k+10
  let r := 33*k+32
  have hb : b=6*k+7 := rfl
  have hc : c=22*k+21 := rfl
  have hc' : c=2*n+1 := by dsimp [n]; omega
  have hr : r=33*k+32 := rfl
  have hL : L 7 b=6*k+12 := by unfold L; omega
  have hD : 7+b+c-2=28*k+33 := by omega
  have hlo : (7+b+c-2)*(r-1)+(3*k+6)=7*b*c := by
    rw [hD,show r-1=33*k+31 by omega,hb,hc]
    ring
  have hhi : 7*b*c+(25*k+27)=(7+b+c-2)*r := by rw [hD,hb,hc,hr]; ring
  have hR : expected 7 b c=r := by
    unfold expected
    exact (ceil_eq_iff (by omega : 0<7+b+c-2) (by omega : 0<r)).2 ⟨by omega,by omega⟩
  have hstrict : Strict 7 b c := by
    refine ⟨by decide, by omega,by omega,?_⟩
    unfold Upper
    rw [show b-1=6*k+6 by omega,show 7-1=6 by decide]
    rw [Nat.mul_add,Nat.mul_comm 6 (6*k),Nat.mul_assoc]
    omega
  have hout : ¬ Wide.Certified 7 b c := by
    unfold Wide.Certified Wide.Gate
    omega
  have hpair : 2*(7*b)≤2*r+3*L 7 b := by
    rw [hb,hr,hL]
    omega
  have hsingle : (7-2)*(b-2)≤r-2 := by omega
  refine ⟨hstrict,by omega,hout,?_⟩
  rw [hR,hc']
  exact grid_odd_tail (t:=3) (s:=2) (by decide) (by decide) hstrict.ordered₁
    (by decide) (by dsimp [n,r]; omega) hpair hsingle

#print axioms odd_family
end RectangularH3.ShortPencil.Hetero
