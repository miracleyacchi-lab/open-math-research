import EarlyThirdBalancedApplication100
import EarlyThirdRankSurplus100
import EarlyThirdBalancedPointwise100

namespace RectangularH3.EarlyTransport46
open scoped Nat BigOperators

/-- Complete uniform pure route of THIRD_GAP §3 in original dimensions:
canonical owner differences, exact quota rounding, no assumed Hall or rank
conditions. The separate direct-four equality branch is not used here. -/
theorem third_gap_analytic_pure_grid100 {a b : ℕ}
    (ha : 25 ≤ a) (hb : 6*a ≤ b) (hb' : 696 ≤ b)
    (hne : expected a b (a+b+1) ≠ (a*(2*b+3)) ⌈/⌉ 4) :
    GridSpan a b (a+b+1) (expected a b (a+b+1)) := by
  let c := a+b+1
  let r := expected a b c
  let m := b/2
  let σ := thirdRankSurplus100 a b
  let M := balancedOwner100 a r
  have ha0 : 0<a := by omega
  have hp : b=2*m ∨ b=2*m+1 := by dsimp [m]; omega
  have hm : 348≤m := by dsimp [m]; omega
  have hmA : 3*a≤m := by dsimp [m]; omega
  obtain ⟨lo,hi⟩ := third_gap_rank_window100 ha hb hne
  change a*(7*b+9) ≤ 7*(2*r) at lo
  change 2*(2*r)<a*(2*b+3) at hi
  obtain ⟨hσlt,hσ⟩ := third_rank_surplus100 ha hb
  change σ<2*a+2*b-1 at hσlt
  change (σ:ℤ)=(r:ℤ)*((2*a+2*b-1 : ℕ):ℤ)-(a:ℤ)*b*(a+b+1) at hσ
  rw [Nat.cast_sub (by omega : 1≤2*a+2*b), Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_one] at hσ
  have hσ' : (σ:ℤ)=(r:ℤ)*((a:ℤ)+b+c-2)-(a:ℤ)*b*c := by dsimp [c]; rw [hσ]; ring
  have hσlt' : σ<2*a+4*m+1 := by omega
  obtain ⟨_,hM,_,hPts⟩ := third_balanced_pointwise100 ha hb hb' hne
  apply third_grid_of_balanced_pointwise100 ha hm (by omega : 2*m≤b) lo hi hσ'
    (fun g => ⟨(hM g).1,(hM g).2.1⟩)
  · intro g
    have hh := (hPts g).1
    change a-1≤c-(M g+M ((finRotate a).symm g)) at hh
    exact (by omega : 24≤a-1).trans hh
  · exact fun g => (hPts g).2.1
  · exact fun g => (hPts g).2.2.1
  · intro g
    have hδ : a*balancedOwner100 a σ g ≤ σ+a := by
      simpa only [balancedOwner100, Nat.add_mul,Nat.one_mul] using
        third_balanced_slack_le100 (σ:=σ) (x:=g.val*σ) ha0
    obtain ⟨_,h⟩ := third_slack_pointwise100 ha hmA hσlt' hδ
      (hPts g).2.2.1 (hPts g).2.2.2
    have hx : 0≤thirdX100 b c r M g := by have h := (hPts g).2.2.1; change (m:ℤ) ≤ 4*thirdX100 b c r M g at h; omega
    change 2*(thirdX100 b c r M g+(balancedOwner100 a σ g:ℤ)) ≤ 5*(m:ℤ) at h
    rw [← Int.toNat_of_nonneg hx] at h
    exact_mod_cast h

#print axioms third_gap_analytic_pure_grid100
end RectangularH3.EarlyTransport46
