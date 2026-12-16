import Target

/-! Exact arithmetic residue in the odd second-normal layer. Each
additional paired donor block contributes one extra owner slot. -/
namespace RectangularH3.Gale

variable {a b c m : ℕ}

theorem odd_critical_budget (h : Strict a b c) (hE : deficit a b c = L a b+2)
    (hodd : a+b=2*m+1) :
    let r := expected a b c
    c ≤ r ∧ 2*c ≤ 2*((r-c)*(m-1))+(r-c) := by
  let r := expected a b c
  have ha := h.first
  have hb := h.ordered₁
  have hm : 0 < m := by omega
  have hL : L a b = 2*m-1 := by unfold L; omega
  have hN : a*b = r + (2*m+1) := by
    unfold deficit at hE
    change _ - r = _ at hE
    omega
  have hden : a+b+c-2 = L a b+c := by unfold L; omega
  have hp : a*b*c ≤ (L a b+c)*r := by
    apply (_root_.ceilDiv_le_iff_le_mul (show 0 < L a b+c by unfold L; omega)).mp
    rw [← hden]
    exact le_rfl
  have hc₀ : (2*m+1)*c ≤ (2*m-1)*r := by
    rw [hN,hL,Nat.add_mul r (2*m+1) c,Nat.add_mul (2*m-1) c r,Nat.mul_comm c r] at hp
    omega
  have hc₁ : (2*m-1)*c + 2*c ≤ (2*m-1)*r := by
    conv_lhs at hc₀ => rw [show 2*m+1=(2*m-1)+2 by omega,Nat.add_mul]
    exact hc₀
  have hc : c ≤ r := by
    by_contra! hn
    have hh := Nat.mul_le_mul_left (2*m-1) hn.le
    omega
  have hbudget : 2*c ≤ (r-c)*(2*m-1) := by
    rw [Nat.sub_mul,Nat.mul_comm r (2*m-1),Nat.mul_comm c (2*m-1)]
    omega
  have he : (r-c)*(2*m-1)=2*((r-c)*(m-1))+(r-c) := by
    rw [show 2*m-1=2*(m-1)+1 by omega,Nat.mul_add,Nat.mul_one]
    ring
  exact ⟨hc,hbudget.trans_eq he⟩

theorem exactly_shared_needed (h : Strict a b c) (hE : deficit a b c = L a b+2)
    (hodd : a+b=2*m+1) :
    let d := expected a b c-c
    c ≤ d*(m-1) ∨ ∃ k : ℕ, 0 < k ∧ 2*k ≤ d ∧ c = d*(m-1)+k := by
  let d := expected a b c-c
  change c ≤ d*(m-1) ∨ ∃ k : ℕ, 0 < k ∧ 2*k ≤ d ∧ c = d*(m-1)+k
  have hb := (odd_critical_budget h hE hodd).2
  change 2*c ≤ 2*(d*(m-1))+d at hb
  by_cases hc : c ≤ d*(m-1)
  · exact Or.inl hc
  · have hlt : d*(m-1) < c := Nat.lt_of_not_ge hc
    let k := c - d*(m-1)
    have hk₀ : 0 < k := Nat.sub_pos_of_lt hlt
    have hk : c = d*(m-1)+k := (Nat.add_sub_of_le hlt.le).symm
    have hb' : 2*(d*(m-1)+k) ≤ 2*(d*(m-1))+d := hk ▸ hb
    rw [Nat.mul_add] at hb'
    exact Or.inr ⟨k,hk₀,by omega,hk⟩

#print axioms exactly_shared_needed
end RectangularH3.Gale
