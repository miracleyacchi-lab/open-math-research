import BalancedAdaptivePhysical2258
import OfficialAfterBalancedD8Paper2232

namespace RectangularH3.Backwards107
open scoped Nat BigOperators
open EarlyTransport46

private theorem allocate_padding_2258 {ι : Type*} (s : Finset ι) (cap : ι → ℕ)
    (n : ℕ) (hn : n ≤ ∑ i ∈ s, cap i) :
    ∃ x : ι → ℕ, (∑ i ∈ s, x i) = n ∧ ∀ i ∈ s, x i ≤ cap i := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty =>
    simp only [Finset.sum_empty] at hn
    have hn' : n=0 := by omega
    exact ⟨fun _ => 0, by simp [hn'],by simp⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi] at hn
    let k := min n (cap i)
    have hk : k≤n := min_le_left _ _
    have hc : k≤cap i := min_le_right _ _
    have hRest : n-k ≤ ∑ j ∈ s, cap j := by
      dsimp only [k]
      omega
    obtain ⟨x,hx,hcap⟩ := ih (n-k) hRest
    let y (j : ι) := if j=i then k else x j
    have hi' (j : ι) (hj : j∈s) : j≠i := by
      rintro rfl
      exact hi hj
    have hy : ∑ j ∈ s, y j = ∑ j ∈ s, x j :=
      Finset.sum_congr rfl fun j hj => by simp only [y,if_neg (hi' j hj)]
    refine ⟨y,?_,?_⟩
    · rw [Finset.sum_insert hi,hy,hx]
      simp only [y,if_pos rfl]
      omega
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simpa only [y,if_pos rfl] using hc
      · simpa only [y,if_neg (hi' j hj)] using hcap j hj

/-- Aggregate slack may be redistributed, retaining all exact physical
    owner, receiver and rank conditions from the old balanced construction. -/
def adaptiveBalancedQuotaHit2258 (a b c : ℕ) : Prop :=
  let r := expected a b c
  let m := b/2
  let σ := r*(a+b+c-2)-a*b*c
  let M := balancedOwner100 a r
  let X := thirdX100 b c r M
  let U := 5*m/2
  25≤a ∧ 348≤m ∧ a*(7*b+9)≤7*(2*r) ∧ 2*(2*r)<a*(2*b+3) ∧
  (∀ g : Fin a, (m≤M g ∧ M g≤m+2) ∧
    24≤c-(M g+M ((finRotate a).symm g)) ∧ m-1≤b-M g ∧
    (m:ℤ)≤4*X g ∧ (X g).toNat≤U) ∧
  σ ≤ ∑ g, (U-(X g).toNat)

theorem valid_adaptive_balanced_quota_2258 : Valid adaptiveBalancedQuotaHit2258 := by
  intro a b c hs h
  rcases h with ⟨ha,hm,hlo,hhi,hrow,hcap⟩
  let r := expected a b c
  let m := b/2
  let σ := r*(a+b+c-2)-a*b*c
  let M := balancedOwner100 a r
  let X := thirdX100 b c r M
  let U := 5*m/2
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
  obtain ⟨pad,hSum,hpad⟩ := allocate_padding_2258 Finset.univ
    (fun g : Fin a => U-(X g).toNat) σ hcap
  apply third_grid_of_balanced_adaptive_pad_2258 ha hm hmb hlo hhi hσ
    (fun g => (hrow g).1) (fun g => (hrow g).2.1) (fun g => (hrow g).2.2.1)
    (fun g => (hrow g).2.2.2.1) pad hSum
  intro g
  have hh : (X g).toNat≤U := (hrow g).2.2.2.2
  have hp := hpad g (Finset.mem_univ g)
  change 2*((X g).toNat+pad g)≤5*m
  dsimp only [U] at hh hp
  omega

abbrev scopeAfterAdaptiveBalanced2258 :=
  afterHit scopeAfterBalancedD8Paper2232 adaptiveBalancedQuotaHit2258

theorem official_after_adaptive_balanced_quota_2258 :
    H3Exact ↔ Ends scopeAfterAdaptiveBalanced2258 :=
  official_after_balanced_d8_paper_2232.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_adaptive_balanced_quota_2258)).trans all_iff_ends)

#print axioms valid_adaptive_balanced_quota_2258
#print axioms official_after_adaptive_balanced_quota_2258
end RectangularH3.Backwards107
