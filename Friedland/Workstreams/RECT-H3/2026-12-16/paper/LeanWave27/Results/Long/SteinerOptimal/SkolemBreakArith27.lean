import SteinerRounding27

namespace RectangularH3.ShortPencil.Steiner.Break

/-- No alternate orientation admits even one eligible pair or triple.
The elementary comparison P(n)≥P(a), P(x)=x(c+2−x), is used once. -/
theorem alternate_cost {n a c l r : ℕ} (ha : 7≤a) (han : a≤n) (hs : a+n≤c)
    (h3 : 3*a≤c) (hl : l+2=n+c) (hr : 3*r≤c*a+2) :
    2*r+n*l<2*(n*c) ∧ 3*r+n*l<3*(n*c) := by
  have hquad : n*n+c*a≤n*c+a*a := by
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le han
    obtain ⟨e,he⟩ := Nat.exists_eq_add_of_le hs
    calc
      _ ≤ n*n+c*a+d*e := Nat.le_add_right _ _
      _ = _ := by rw [he,hd]; ring
  have hca := Nat.mul_le_mul_right a h3
  rw [Nat.mul_assoc] at hca
  have hc : n*l+2*n=n*n+n*c := by
    calc
      _ = n*(l+2) := by ring
      _ = _ := by rw [hl]; ring
  omega

theorem force_whole_head {a b c q r l : ℕ} (hl : 2<l) (hr : 3*r≤c*a+2)
    (he : 3*(a*b)=a*(l+c)) (hp : 3*(a*b)≤3*r+q*l) : a≤q := by
  by_contra! h
  have hx := Nat.mul_le_mul_right l (show q+1≤a by omega)
  rw [Nat.add_mul,one_mul] at hx
  rw [Nat.mul_add,Nat.mul_comm a c] at he
  omega

theorem no_padded_whole_head {a c s r : ℕ} (ha : 7≤a) (hs : c<3*s)
    (hr : 3*r≤c*a+2) : r<s*a := by
  have hx := Nat.mul_le_mul_right a (show c+1≤3*s by omega)
  rw [Nat.add_mul,one_mul,Nat.mul_assoc] at hx
  omega

/-- A pair-only strategy cannot afford even the owners of its pair planes,
independently of the terminal one-plane loss. -/
theorem too_many_pairs {a b c t r l : ℕ} (ha : a%6=1) (hc : 2*a+5<c)
    (hl : 4<l) (hr : 3*r≤c*a+2) (he : 3*(a*b)=a*(l+c))
    (hp : 2*(a*b)≤2*r+t*l) : r<c/2*t := by
  have ht : 2*a≤3*t := by
    by_contra! h
    have hx := Nat.mul_le_mul_right l (show 3*t+1≤2*a by omega)
    rw [Nat.add_mul,one_mul,Nat.mul_assoc,Nat.mul_assoc] at hx
    rw [Nat.mul_add,Nat.mul_comm a c] at he
    omega
  have hn := Nat.mul_le_mul_left (c/2) (show 2*a+1≤3*t by omega)
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm (c/2) 3] at hn
  have hca : c*a≤c/2*(2*a)+a := by
    calc
      _ ≤ (c/2*2+1)*a := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  omega

#print axioms alternate_cost
#print axioms too_many_pairs
end RectangularH3.ShortPencil.Steiner.Break
