import SlimFifthDegree13ArithmeticDec27
open RectangularH3 RectangularH3.Backwards107 RectangularH3.PaperPencil
open RectangularH3.Backwards107.YearEnd
namespace RectangularH3.V24Peak

set_option maxHeartbeats 2500000

def threshold (x : ℕ) := max (max 676 ((x+8)/3-Nat.sqrt x)) (14*Nat.sqrt x+2)

theorem bound {a b : ℕ} (h : threshold (a^2)≤b) :
    a^2≤3*(a+b-2) ∧ 14*a+2≤b := by
  unfold threshold at h
  rw [Nat.pow_two,Nat.sqrt_eq] at h
  rw [Nat.pow_two]
  omega

theorem activeCost {a b j q : ℕ} (ha : 25≤a) (hj : 3≤j) (ja : 3*j≤a+2)
    (hw : threshold (a^2) ≤ b) (l : j≤q) (u : q≤j+1) :
    let k := j+2
    let d := j+1
    let v := a-2*j-2
    1 ≤ q ∧ 1 ≤ k-1 ∧ v≤a-k ∧ 1+v≤a-d ∧ 1+v+1+(k-q)*(d-1)≤a ∧
    (k-1)^2≤b-1 ∧ (k-1)*d*(a-k)≤(b-1)*v := by
  intro k d v
  obtain ⟨h,w⟩ := bound hw
  have cap : 676≤b := by unfold threshold at hw;omega
  have e : (j+1)*(j+1)≤b-1 := by
    have i : 5*(j+1)≤2*a := by omega
    have z := Nat.mul_le_mul i i
    have h' : a^2 + 6 ≤ 3*(a+b) := by omega
    nlinarith [show b≤b-1+1 by omega]
  have p : (j+1)*(j+1)*(a-k)≤(b-1)*v := by
    have prod (x y : ℕ) (xp : 0<x) (one : x*(a-k)≤y*v)
        (two : y*((j+1)*(j+1))≤x*(b-1)) : (j+1)*(j+1)*(a-k)≤(b-1)*v := by
      apply Nat.le_of_mul_le_mul_left _ xp
      nlinarith only [Nat.mul_le_mul_left ((j+1)*(j+1)) one,Nat.mul_le_mul_right v two]
    have z := Nat.mul_le_mul (show 3*(j+1)≤a+5 by omega) (show 3*(j+1)≤a+5 by omega)
    have sq (y : ℕ) (hy : j+1≤y) := Nat.mul_le_mul hy hy
    have h' : a^2 + 6 ≤ 3*(a+b) := by omega
    by_cases big : 50≤a
    · apply prod 3 7 (by decide) (by unfold k v;omega)
      nlinarith [show b≤b-1+1 by omega]
    by_cases h49 : a=49
    · apply prod 13 30 (by decide) (by unfold k v;omega)
      have c := sq 18 (by omega)
      subst a;norm_num at h';omega
    by_cases h46 : 46≤a
    · apply prod 3 7 (by decide) (by unfold k v;omega)
      have c := sq 17 (by omega)
      omega
    by_cases mid : 34≤a
    · apply prod 2 5 (by decide) (by unfold k v;omega)
      have c := sq 16 (by omega)
      omega
    · apply prod 1 3 (by decide) (by unfold k v;omega)
      have c := sq 12 (by omega)
      omega
  have g := Nat.mul_le_mul_right (d-1) (show k-q≤2 by unfold k;omega)
  rw [show k-1=j+1 by unfold k;omega,Nat.pow_two]
  unfold d k v at *
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,p⟩
#print axioms activeCost
end RectangularH3.V24Peak
