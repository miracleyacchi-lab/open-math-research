import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

/-! Resource arithmetic for the common-divisor ribbon construction. -/
namespace RectangularH3.Wide29
variable {q m g d e n u v : ℕ}

theorem dilated_tile (hm : 1≤m) (hg : 1≤g) (hq : m*g+2≤q)
    (hmod : q%m≤q/m+g) :
    ∃ n u v : ℕ, 1≤n ∧ u+v=m+1 ∧ u*n+v*(n+1)=q-g ∧
      m*n≤q ∧ (v=0 ∨ m*(n+1)≤q) ∧ q≤m*n+n+m+g := by
  have hgm : m+g≤m*g+1 := by
    have h := Nat.mul_le_mul_right (g-1) hm
    rw [Nat.one_mul,Nat.mul_sub,Nat.mul_one] at h
    have := Nat.le_mul_of_pos_right m hg
    omega
  have hcap : q-g≤(m+1)*(q/m) := by
    have h := Nat.div_add_mod q m
    rw [Nat.add_mul,Nat.one_mul]
    generalize q/m=t at h hmod ⊢
    generalize q%m=r at h hmod
    omega
  let n := (q-g)/(m+1)
  let v := (q-g)%(m+1)
  let u := m+1-v
  have hv : v<m+1 := Nat.mod_lt _ (by omega)
  have hn : 1≤n := Nat.div_pos (by omega) (by omega)
  have hu : u+v=m+1 := Nat.sub_add_cancel hv.le
  have he : (m+1)*n+v=q-g := Nat.div_add_mod _ _
  have ht : u*n+v*(n+1)=(u+v)*n+v := by ring
  rw [hu,he] at ht
  have hw : v=0 ∨ m*(n+1)≤q := by
    by_cases hz : v=0
    · exact .inl hz
    have hn' : n<q/m := Nat.lt_of_mul_lt_mul_left
      (show (m+1)*n<(m+1)*(q/m) by omega)
    exact .inr ((Nat.mul_le_mul_left m hn').trans (Nat.mul_div_le _ _))
  rw [Nat.add_mul,Nat.one_mul] at he
  exact ⟨n,u,v,hn,hu,ht,by omega,hw,by omega⟩

theorem dilated_room (hg : 1≤g) (he : 2≤e) (hd : d=e*g)
    (hm : m≤e) (hn : 1≤n) (h : q≤m*n+n+m+g) :
    q+d≤(d+1)*(e*n)+m*n := by
  have h₁ := Nat.mul_le_mul_right g he
  have h₂ := Nat.le_mul_of_pos_right e hn
  have h₃ := Nat.mul_le_mul_left d (show 2≤e*n by omega)
  have h₄ := Nat.le_mul_of_pos_left (n-1) (show 0<e by omega)
  rw [Nat.mul_sub,Nat.mul_one] at h₄
  rw [Nat.add_mul,Nat.one_mul]
  omega

theorem dilated_tally (hg : g≤q) (hu : u+v=m+1)
    (ht : u*n+v*(n+1)=q-g) (hn : m*n≤q)
    (hv : v=0 ∨ m*(n+1)≤q) :
    u*(q-m*n)+v*(q-m*(n+1))=q+m*g := by
  have hh : v*((q-m*(n+1))+m*(n+1))=v*q := by
    rcases hv with h|h
    · rw [h,Nat.zero_mul,Nat.zero_mul]
    · rw [Nat.sub_add_cancel h]
  apply Nat.add_right_cancel (m:=m*(q-g))
  calc
    _ = u*((q-m*n)+m*n)+v*((q-m*(n+1))+m*(n+1)) := by rw [←ht];ring
    _ = (u+v)*q := by rw [hh,Nat.sub_add_cancel hn,Nat.add_mul]
    _ = _ := by rw [hu,Nat.add_assoc,←Nat.mul_add,Nat.add_sub_of_le hg];ring

#print axioms dilated_tile
#print axioms dilated_room
#print axioms dilated_tally
end RectangularH3.Wide29
