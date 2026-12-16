import WideTiling36

/-! Exact balanced-owner arithmetic. No quadratic separation between
the numerator excess and the denominator is imposed. -/
namespace RectangularH3.Wide29
variable {s q d n : ℕ}

theorem balance_criterion (_hs : 1≤s) :
    q%s≤q/s+1 ↔ q-1≤(s+1)*(q/s) := by
  have h := Nat.div_add_mod q s
  rw [Nat.add_mul,Nat.one_mul]
  generalize q/s=m at h ⊢
  generalize q%s=r at h ⊢
  omega

theorem balanced_tile (hs : 1≤s) (hq : s+2≤q) (hm : q%s≤q/s+1) :
    ∃ n m t : ℕ, 1≤n ∧ m+t=s+1 ∧ m*n+t*(n+1)=q-1 ∧
      s*n≤q ∧ (t=0 ∨ s*(n+1)≤q) ∧ q≤s*n+n+s+1 := by
  let n := (q-1)/(s+1)
  let t := (q-1)%(s+1)
  let m := s+1-t
  have ht : t<s+1 := Nat.mod_lt _ (by omega)
  have hn : 1≤n := Nat.div_pos (by omega) (by omega)
  have ht' : m+t=s+1 := Nat.sub_add_cancel ht.le
  have he : (s+1)*n+t=q-1 := Nat.div_add_mod _ _
  have hj : m*n+t*(n+1)=(m+t)*n+t := by ring
  rw [ht',he] at hj
  have hu : t=0 ∨ s*(n+1)≤q := by
    by_cases hz : t=0
    · exact .inl hz
    have h := (balance_criterion hs).mp hm
    have hn' : n<q/s := Nat.lt_of_mul_lt_mul_left
      (show (s+1)*n<(s+1)*(q/s) by omega)
    exact .inr ((Nat.mul_le_mul_left s hn').trans (Nat.mul_div_le _ _))
  rw [Nat.add_mul,Nat.one_mul] at he
  exact ⟨n,m,t,hn,ht',hj,by omega,hu,by omega⟩

theorem balanced_room (hd : 2≤d) (hs : s≤d) (hn : 1≤n)
    (h : q≤s*n+n+s+1) : q+d≤(d+1)*(d*n)+s*n := by
  have h₁ := Nat.mul_le_mul_right n hd
  have h₂ := Nat.mul_le_mul_left d h₁
  have h₃ : 2*d≤d*(2*n) := by
    rw [Nat.mul_comm 2 d]
    exact Nat.mul_le_mul_left d (by omega)
  rw [Nat.add_mul,Nat.one_mul]
  omega

#print axioms balance_criterion
#print axioms balanced_tile
#print axioms balanced_room
end RectangularH3.Wide29
