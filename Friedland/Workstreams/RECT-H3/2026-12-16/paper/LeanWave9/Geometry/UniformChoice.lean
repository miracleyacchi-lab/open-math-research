import Mathlib.Algebra.Order.Floor.Div
namespace RectangularH3.Packet.Multi
variable {a b c m : ℕ}
theorem choose {a b c m : ℕ} (hshape :
    0<m ∧ m<b ∧ b≤2*m ∧ 2*m<c ∧ c<a*m) :
    ∃ k d e n : ℕ, b=m+k ∧ c=m+d*m+e ∧ d+2≤a ∧ 1≤d ∧
        0<k ∧ 0<e ∧ 0<n ∧ d*(k-1)+n=m ∧ (e≤m ∨ n≤k) := by
  obtain ⟨hm,hmb,hbm,hcm,hca⟩ := hshape
  let k := b-m
  let v := (c-1)/m-1
  let u := (m-1)/(k-1)
  let d := if k=1 then v else min u v
  let e := c-(d+1)*m
  let n := m-d*(k-1)
  have hk : 0<k := by dsimp [k]; omega
  have hkm : k≤m := by dsimp [k]; omega
  have hv₀ : 2≤(c-1)/m := (Nat.le_div_iff_mul_le hm).2 (by omega)
  have hv : 1≤v := by dsimp [v]; omega
  have hu (h : k≠1) : 1≤u := (Nat.le_div_iff_mul_le (show 0<k-1 by omega)).2 (by simp; omega)
  have hd : 1≤d ∧ d≤v := by
    by_cases H : k=1
    · simp only [d,if_pos H]
      exact ⟨hv,le_rfl⟩
    · simp only [d,if_neg H]
      exact ⟨le_min (hu H) hv,min_le_right _ _⟩
  have hdtop : (d+1)*m≤c-1 :=
    (Nat.le_div_iff_mul_le hm).1 (by dsimp only [v] at hd; omega)
  have hD : d+2≤a := by
    by_contra! h
    have hLe := Nat.mul_le_mul_right m (show a≤d+1 by omega)
    omega
  have hn : 0<n := by
    by_cases h : k=1
    · simp [n,h,hm]
    · have hh : d≤u := by simp only [d, if_neg h]; exact min_le_left _ _
      have hsu : d*(k-1)≤m-1 :=
        (Nat.le_div_iff_mul_le (show 0<k-1 by omega)).1 hh
      dsimp only [n]
      omega
  have he : 0<e := by dsimp only [e]; omega
  have hsplit : c=m+d*m+e := by
    have hstep : (d+1)*m=m+d*m := by rw [Nat.add_mul,Nat.one_mul,Nat.add_comm]
    unfold e
    rw [hstep] at hdtop ⊢
    omega
  have he_range (hh : d=v) : e≤m := by
    have hs : d+1=(c-1)/m := by rw [hh]; dsimp only [v]; omega
    have rem := Nat.mod_lt (c-1) hm
    have iden := Nat.mod_add_div (c-1) m
    dsimp only [e]
    rw [hs, Nat.mul_comm]
    omega
  have hn_range (hh : d=u) (hp : k≠1) : n≤k := by
    have hpos : 0<k-1 := by omega
    have hlt := Nat.mod_lt (m-1) hpos
    have heq := Nat.mod_add_div (m-1) (k-1)
    dsimp only [n]
    rw [hh, Nat.mul_comm]
    change (m-1)%(k-1)+(k-1)*u=m-1 at heq
    omega
  have hEither : e≤m ∨ n≤k := by
    by_cases H : k=1
    · exact Or.inl (he_range (if_pos H))
    · by_cases hz : u≤v
      · exact Or.inr (hn_range (by unfold d; rw [if_neg H,min_eq_left hz]) H)
      · exact Or.inl (he_range (by unfold d; rw [if_neg H,min_eq_right (le_of_not_ge hz)]))
  exact ⟨k,d,e,n,by dsimp only [k]; omega,hsplit,hD,hd.1,hk,he,hn,
    by dsimp only [n] at *; omega,hEither⟩

#print axioms choose
end RectangularH3.Packet.Multi
