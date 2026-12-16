import Lean.Elab.Tactic.Omega
import Lean.Meta.Tactic.AC.Main
import Lean.Elab.Tactic.Simp
import Lean.Elab.Tactic.RCases

namespace RectangularH3.PencilBudget31

theorem sharp_slack_bounds {a b c r q L S : Nat}
    (hab : a ≤ b) (hbc : b < c) (hL : L = a+b-2)
    (he : 3*r = c*q+1) (hS : 3*a*b+S = 3*r+q*L)
    (hceil : r*(L+c) < a*b*c+(L+c)) :
    S ≤ 6 ∧ (L+3 ≤ c → S ≤ 4) := by
  have eq : 3*(r*(L+c)) = 3*a*b*c+L+c*S := by
    calc
      _ = (3*r)*(L+c) := (Nat.mul_assoc ..).symm
      _ = (3*r)*L+(3*r)*c := Nat.mul_add ..
      _ = (c*q+1)*L+(3*r)*c := congrArg (fun x => x*L+(3*r)*c) he
      _ = (q*L)*c+L+(3*r)*c := by rw [Nat.add_mul,Nat.one_mul]; ac_rfl
      _ = (3*r+q*L)*c+L := by rw [Nat.add_mul]; ac_rfl
      _ = (3*a*b+S)*c+L := by rw [← hS]
      _ = _ := by rw [Nat.add_mul]; ac_rfl
  have q₁ := Nat.mul_lt_mul_of_pos_left hceil (show 0 < (3:Nat) by decide)
  rw [eq] at q₁
  have q₂ : 3*(a*b*c+(L+c)) = 3*a*b*c+3*L+3*c := by
    simp only [Nat.mul_add]; ac_rfl
  rw [q₂] at q₁
  have hsmall : c*S < 2*L+3*c := by omega
  constructor
  · by_cases hb : S ≤ 6
    · exact hb
    have hs : 7 ≤ S := by omega
    have hh := Nat.mul_le_mul_left c hs
    have hL' : L < 2*c := by omega
    omega
  · intro hc
    by_cases hb : S ≤ 4
    · exact hb
    have hs : 5 ≤ S := by omega
    have hh := Nat.mul_le_mul_left c hs
    omega

theorem sharp_near_width {a b c r q L S : Nat}
    (ha : 2 ≤ a) (hab : a ≤ b) (hq : q ≤ a) (hL : L = a+b-2)
    (he : 3*r = c*q+1) (hS : 3*a*b+S = 3*r+q*L) :
    2*b-a+2 ≤ c ∧ (c ≤ L+2 → b ≤ 2*a-2) := by
  have hs : 3*a*b+S = q*(L+c)+1 := by
    rw [hS,he,Nat.mul_add]
    ac_rfl
  have h3b : 3*b ≤ L+c := by
    by_cases hb : 3*b ≤ L+c
    · exact hb
    have hh : L+c+1 ≤ 3*b := by omega
    have hm := Nat.mul_le_mul_left a hh
    have hq' := Nat.mul_le_mul_right (L+c) hq
    rw [Nat.mul_add,Nat.mul_one] at hm
    have heq : a*(3*b) = 3*a*b := by ac_rfl
    rw [heq] at hm
    omega
  constructor
  · omega
  · intro hc
    omega

/-- The first head inequality already precludes using a non-maximal
third axis at expected ceiling rank in a strict rectangular format. -/
theorem nonmaximal_third_impossible {p w c q r : Nat}
    (hp : 4 ≤ p) (hw : w ≤ p) (hc : p < c) (hq : q ≤ p)
    (hbudget : 3*p*c ≤ 3*r+q*(p+c-2))
    (hceil : r*(p+w+c-2) < p*w*c+(p+w+c-2)) : False := by
  let d := c-p
  let D := p+w+c-2
  let J := c+d+1
  let T := J+1
  have hd : c=p+d := by dsimp [d]; omega
  have hT : (p+c-2)+T=3*c := by dsimp [T,J]; omega
  have hJD : 3*w*c ≤ J*D := by
    by_cases h : 3*w ≤ D
    · have hm := Nat.mul_le_mul_right c h
      rw [Nat.mul_comm D c] at hm
      have hj := Nat.mul_le_mul_right D (show c ≤ J by dsimp [J]; omega)
      omega
    · have hw' : w=p := by dsimp [D] at h;omega
      have hd' : d=1 := by dsimp [D] at h;omega
      have hD : D+1=3*w := by dsimp [D];omega
      have hJ : J=c+2 := by dsimp [J];omega
      have hsmall : c ≤ 2*D := by dsimp [D];omega
      rw [← hD, hJ, Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.mul_comm c D]
      omega
  have hTD : 3*w*c+D ≤ T*D := by
    dsimp [T]
    rw [Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add_right hJD _
  have hTr : p*T ≤ 3*r := by
    have hq' := Nat.mul_le_mul_right (p+c-2) hq
    have hs : p*(p+c-2)+p*T=3*p*c := by
      rw [← Nat.mul_add,hT]
      ac_rfl
    omega
  have hlow := Nat.mul_le_mul_left p hTD
  have hh := Nat.mul_le_mul_right D hTr
  have hp' := Nat.mul_le_mul_right D (show 3 ≤ p by omega)
  have hhigh := Nat.mul_lt_mul_of_pos_left hceil (show 0 < (3:Nat) by decide)
  change 3*(r*D)<3*(p*w*c+D) at hhigh
  have eq1 : p*(3*w*c+D)=3*(p*w*c)+p*D := by rw [Nat.mul_add];ac_rfl
  have eq2 : p*(T*D)=(p*T)*D := (Nat.mul_assoc ..).symm
  have eq3 : 3*(p*w*c+D)=3*(p*w*c)+3*D := Nat.mul_add ..
  have eq4 : (3*r)*D=3*(r*D) := Nat.mul_assoc ..
  rw [eq1,eq2] at hlow
  rw [eq4] at hh
  rw [eq3] at hhigh
  omega

#print axioms sharp_slack_bounds
#print axioms sharp_near_width
#print axioms nonmaximal_third_impossible
end RectangularH3.PencilBudget31
