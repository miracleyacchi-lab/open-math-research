import OfficialA17Last2232

namespace RectangularH3.Backwards107
open scoped Nat
open EarlyTransport46

/-- Exact numerical inputs to the accepted balanced geometric construction.
No sufficient 6*a width bound, fixed rank-Four exclusion or fixed third axis
is substituted for the pointwise inputs of the geometric theorem. -/
def balancedQuotaHit2232 (a b c : ℕ) : Prop :=
  let r := expected a b c
  let m := b/2
  let σ := r*(a+b+c-2)-a*b*c
  let M := balancedOwner100 a r
  25≤a ∧ 348≤m ∧ a*(7*b+9)≤7*(2*r) ∧ 2*(2*r)<a*(2*b+3) ∧
  ∀ g : Fin a,
    (m≤M g ∧ M g≤m+2) ∧
    24≤c-(M g+M ((finRotate a).symm g)) ∧
    m-1≤b-M g ∧
    (m:ℤ)≤4*thirdX100 b c r M g ∧
    2*((thirdX100 b c r M g).toNat+balancedOwner100 a σ g)≤5*m

theorem valid_balanced_quota_hit_2232 : Valid balancedQuotaHit2232 := by
  intro a b c hs h
  rcases h with ⟨ha,hm,hlo,hhi,hrow⟩
  let r := expected a b c
  let m := b/2
  let σ := r*(a+b+c-2)-a*b*c
  have habc : 2≤a+b+c := by have := hs.first; omega
  have hd : 0<a+b+c-2 := by have := hs.first; omega
  have hprod : a*b*c ≤ r*(a+b+c-2) := by
    rw [Nat.mul_comm r]
    exact (ceilDiv_le_iff_le_mul hd).mp (le_rfl : r≤r)
  have hσ : (σ:ℤ)=(r:ℤ)*((a:ℤ)+b+c-2)-(a:ℤ)*b*c := by
    dsimp only [σ]
    rw [Nat.cast_sub hprod,Nat.cast_mul,Nat.cast_sub habc]
    push_cast
    rfl
  have hmb : 2*m≤b := by dsimp [m]; omega
  apply third_grid_of_balanced_pointwise100 ha hm hmb hlo hhi hσ
  · exact fun g => (hrow g).1
  · exact fun g => (hrow g).2.1
  · exact fun g => (hrow g).2.2.1
  · exact fun g => (hrow g).2.2.2.1
  · exact fun g => (hrow g).2.2.2.2

abbrev scopeAfterBalancedQuotas2232 :=
  afterHit scopeAfterA17Last2232 balancedQuotaHit2232

theorem official_after_balanced_quotas_2232 :
    H3Exact ↔ Ends scopeAfterBalancedQuotas2232 :=
  official_after_a17_last_2232.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_balanced_quota_hit_2232)).trans all_iff_ends)

#print axioms valid_balanced_quota_hit_2232
#print axioms official_after_balanced_quotas_2232
end RectangularH3.Backwards107
