import Plateau
import Mathlib.Tactic.Ring
namespace RectangularH3
open scoped Nat

theorem even_t2_rank_gate2159 {a m : ℕ} (ha : 7≤a) (hm : 7≤m) :
  expected a (2*m) (2*m+a)=a*m+(a+1)/2 ↔
  (a%2=0 ∧ (a-2)*(a-1)<4*m) ∨ (a%2=1 ∧ (a-1)*(a-1)<2*m) := by
  let q := (a+1)/2
  let D := 4*m+2*a-2
  have hq : 1≤q := by dsimp [q]; omega
  have hD : 0<D := by dsimp [D]; omega
  have hDen : a+2*m+(2*m+a)-2=D := by dsimp [D]; omega
  have hDsum : D=4*m+2*(a-1) := by dsimp [D]; omega
  have hN : a*(2*m)*(2*m+a)=a*m*(D+2) := by
    have hh : 2*(2*m+a)=D+2 := by dsimp [D]; omega
    calc
      _ = a*m*(2*(2*m+a)) := by ring
      _ = a*m*(D+2) := by rw [hh]
  have hU : 2*(a*m)≤q*D := by
    have hl := Nat.mul_le_mul_right m (show 2*a≤4*q by dsimp [q]; omega)
    have hu := Nat.mul_le_mul_left q (show 4*m≤D by dsimp [D]; omega)
    calc
      _ = (2*a)*m := by ring
      _ ≤ (4*q)*m := hl
      _ = q*(4*m) := by ring
      _ ≤ q*D := hu
  have hR : 0<a*m+q := by omega
  change expected a (2*m) (2*m+a)=a*m+q ↔ _
  unfold expected
  rw [hDen,hN,ceil_eq_iff hD hR]
  rw [show a*m+q-1=a*m+(q-1) by omega]
  have hL : D*(a*m+(q-1))<a*m*(D+2) ↔ (q-1)*D<2*(a*m) := by
    rw [Nat.mul_add,Nat.mul_add]
    have e : D*(a*m)=a*m*D := by ring
    rw [e,Nat.mul_comm D (q-1),Nat.mul_comm (a*m) 2]
    omega
  have hUpper : a*m*(D+2)≤D*(a*m+q) := by
    rw [Nat.mul_add,Nat.mul_add]
    have e : D*(a*m)=a*m*D := by ring
    rw [e,Nat.mul_comm D q,Nat.mul_comm (a*m) 2]
    omega
  rw [hL,and_iff_left hUpper]
  have eD : (q-1)*D=(q-1)*(4*m)+(q-1)*(2*(a-1)) := by rw [hDsum,Nat.mul_add]
  rw [eD]
  by_cases he : a%2=0
  · have ha' : a=2*(q-1)+2 := by dsimp [q]; omega
    have hl : 2*(a*m)=(q-1)*(4*m)+4*m := by rw [ha']; ring
    have ht : (q-1)*(2*(a-1))=(a-2)*(a-1) := by
      rw [show a-2=2*(q-1) by omega]; ring
    rw [hl,ht]
    simp only [he,true_and,zero_ne_one,false_and,or_false]
    omega
  · have ho : a%2=1 := by omega
    have ha' : a=2*(q-1)+1 := by dsimp [q]; omega
    have hl : 2*(a*m)=(q-1)*(4*m)+2*m := by rw [ha']; ring
    have ht : (q-1)*(2*(a-1))=(a-1)*(a-1) := by
      calc
        _ = (2*(q-1))*(a-1) := by ring
        _ = _ := by rw [show 2*(q-1)=a-1 by omega]
    rw [hl,ht]
    simp only [ho,one_ne_zero,false_and,true_and,false_or]
    omega
#print axioms even_t2_rank_gate2159
end RectangularH3
