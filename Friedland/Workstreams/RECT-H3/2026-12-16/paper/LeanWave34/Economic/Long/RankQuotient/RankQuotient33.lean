import Lean.Elab.Tactic.Omega
import Lean.Meta.Tactic.AC.Main
import Lean.Elab.Tactic.RCases

namespace RectangularH3.RankQuotient33

/-- A division-free test for the exact remainder obstruction in the quotient cap. -/
theorem quotient_mul_iff {d N r c L : Nat} (hc : 0<c) :
    d*N≤d*r+(d*r/c)*L ↔
      d*(N*c)+(d*r%c)*L≤d*(r*(c+L)) := by
  let q := d*r/c
  let s := d*r%c
  have hd : s+c*q=d*r := Nat.mod_add_div _ _
  have h : c*q*L+s*L=(d*r)*L := by
    rw [←Nat.add_mul, Nat.add_comm, hd]
  have h₁ : (d*N)*c = d*(N*c) := Nat.mul_assoc ..
  have h₂ : (d*r+q*L)*c+s*L=d*(r*(c+L)) := by
    calc
      _ = (d*r)*c+(c*q*L+s*L) := by rw [Nat.add_mul]; ac_rfl
      _ = (d*r)*c+(d*r)*L := by rw [h]
      _ = d*(r*(c+L)) := by rw [Nat.mul_add r c L, Nat.mul_add d (r*c) (r*L), Nat.mul_assoc d r c, Nat.mul_assoc d r L]
  constructor
  · intro H
    change d*N≤d*r+q*L at H
    have H' := Nat.mul_le_mul_right c H
    change d*(N*c)+s*L≤d*(r*(c+L))
    omega
  · intro H
    change d*(N*c)+s*L≤d*(r*(c+L)) at H
    apply Nat.le_of_not_gt
    intro hn
    have bad : (d*r+q*L)*c < (d*N)*c :=
      Nat.mul_lt_mul_of_pos_right (by exact hn) hc
    omega

/-- On the sheared side all admissible quotas are multiples of three.
The best such quota is exactly three times the ordinary floor. -/
theorem shear_iff {a N r c L : Nat} (hc : 0<c) :
    (∃ q, a<q ∧ 3∣q ∧ 3*N≤3*r+q*L ∧ c*q≤3*r) ↔
      a<3*(r/c) ∧ N*c+(r%c)*L≤r*(c+L) := by
  have hb : N≤r+(r/c)*L ↔ N*c+(r%c)*L≤r*(c+L) := by
    simpa only [Nat.one_mul] using
      (quotient_mul_iff (d:=1) (N:=N) (r:=r) (L:=L) hc)
  constructor
  · rintro ⟨q,hq,⟨t,eq⟩,hcost,hm⟩
    subst q
    have eq₁ : c*(3*t)=3*(t*c) := by ac_rfl
    have eq₂ : 3*t*L=3*(t*L) := Nat.mul_assoc ..
    rw [eq₁] at hm
    rw [eq₂,←Nat.mul_add] at hcost
    have ht : t≤r/c := (Nat.le_div_iff_mul_le hc).mpr (by omega)
    exact ⟨by omega,hb.mp (Nat.le_trans (by omega)
      (Nat.add_le_add_left (Nat.mul_le_mul_right L ht) _))⟩
  · intro ⟨ha,hr⟩
    let t:=r/c
    have ht : t*c≤r := (Nat.le_div_iff_mul_le hc).mp (show t≤r/c from Nat.le_refl _)
    have H := Nat.mul_le_mul_left 3 (hb.mpr hr)
    rw [Nat.mul_add,←Nat.mul_assoc] at H
    have hM := Nat.mul_le_mul_left 3 ht
    refine ⟨3*t,ha,⟨t,rfl⟩,H,?_⟩
    calc
      _ = 3*(t*c) := by ac_rfl
      _ ≤ _ := hM

#print axioms quotient_mul_iff
#print axioms shear_iff
end RectangularH3.RankQuotient33
