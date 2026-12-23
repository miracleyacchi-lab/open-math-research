import BalancedAll1059
namespace RectangularH3.Backwards107

/-- The previous sufficient size for all four balanced rosters is not
needed to certify rounding. Preserve exactly the true rank instead. -/
theorem variable_balanced_exact_grid1140 {a m p t : ℕ}
    (ha : 7≤a) (hp : p≤1) (ht : 6≤t)
    (hm : 4*((a+t)*(a+t))≤m)
    (hr : expected a (2*m+p) (2*m+p+a-2+t)=a*m+(a*(2*p+t)+3)/4) :
    GridSpan a (2*m+p) (2*m+p+a-2+t) (expected a (2*m+p) (2*m+p+a-2+t)) := by
  let s:=(2*p+t)/4
  have h := Nat.div_add_mod (2*p+t) 4
  have hh := Nat.mod_lt (2*p+t) (by decide : 0<4)
  have hR : 2*p+t=4*s ∨ 2*p+t=4*s+1 ∨ 2*p+t=4*s+2 ∨ 2*p+t=4*s+3 := by
    dsimp [s]
    omega
  rcases hR with h|h|h|h
  · exact variable_balanced_zero_grid_of_rank1059 ha hp ht h hm hr
  · exact variable_balanced_one_grid_of_rank1059 ha hp ht h hm hr
  · exact variable_balanced_two_grid_of_rank1059 ha hp ht h hm hr
  · exact variable_balanced_three_grid_of_rank1059 ha hp ht h hm hr

def balancedExactHit1140 : Scope := fun a b c =>
  ∃ m p t : ℕ, 7≤a ∧ p≤1 ∧ 6≤t ∧ b=2*m+p ∧ c=b+a-2+t ∧
      4*((a+t)*(a+t))≤m ∧ expected a b c=a*m+(a*(2*p+t)+3)/4

theorem valid_balanced_exact1140 : Valid balancedExactHit1140 := by
  intro a b c hs h
  obtain ⟨m,p,t,ha,hp,ht,hb,hc,hm,hr⟩ := h
  subst b
  subst c
  exact variable_balanced_exact_grid1140 ha hp ht hm hr

#print axioms variable_balanced_exact_grid1140
#print axioms valid_balanced_exact1140
end RectangularH3.Backwards107
