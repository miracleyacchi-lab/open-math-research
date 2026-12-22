import G9RankBudgetArithmetic0534
import SmallDeficitSaturation0258
import SmallDeficitCanonical0225

namespace RectangularH3.Backwards107

/-- All the wide donor inputs except for the true Euclidean remainder
are automatic on the exact-gap true rank top above L. No bounded-a
or bounded-b search is used. -/
theorem g9_wide_rank_top_budget0534 {a b c t : ℕ} (hs : Strict a b c)
    (htop : c=smallRankHigh0225 a b (expected a b c))
    (hc : L a b≤c) (ht : 6≤t) (ha : 2*t+1≤a)
    (hgap : deficit a b c=t*(L a b-t+1))
    (hrem : (expected a b c-c)%(t-1)≠0) :
    thirdG9WideBudget1818 a b c := by
  have hab := hs.ordered₁
  have hL : L a b+2=a+b := by unfold L; have := hs.first; omega
  have hw : 4*t≤L a b := by omega
  have he : L a b<deficit a b c := by
    rw [hgap]
    have ht' := Nat.mul_le_mul_right (L a b-t+1) (by omega : 2≤t)
    omega
  have he0 : 0<deficit a b c := by omega
  have hn : c≠Upper a b-1 := fun h => (ne_of_gt he) ((rank_window_saturation0258 hs).1.mp (htop.symm.trans h))
  have htop' : c=min (Upper a b-1) (expected a b c*L a b/deficit a b c) := htop
  have hEq : c=expected a b c*L a b/deficit a b c := by
    by_cases h : Upper a b-1≤expected a b c*L a b/deficit a b c
    · exact (hn (htop'.trans (min_eq_left h))).elim
    · rwa [min_eq_right (by omega)] at htop'
  have hlo : c*deficit a b c≤expected a b c*L a b :=
    (Nat.le_div_iff_mul_le he0).mp (by omega)
  have hhi : expected a b c*L a b<(c+1)*deficit a b c :=
    (Nat.div_lt_iff_lt_mul he0).mp (by omega)
  obtain ⟨u,q,v,hR,hC,hq0,hq1,hv⟩ :=
    g9_rank_top_donor_roster0534 ht hw hc hgap hlo hhi hrem
  have hRb := (g9_rank_top_donor_bounds0534 ht hw hc hgap hlo hhi).1
  have hrank : t≤expected a b c := by omega
  have hsum : expected a b c+t*(L a b-t+1)=a*b := by
    have hr := (strict_rank_range0143 hs).2
    unfold deficit at hgap
    omega
  obtain ⟨_,_,hcrit,_⟩ := Packet.Multi.Spare.ceiling_bounds hs
  have hcrit' : a*b*c≤expected a b c*(L a b+c) := by
    change a*b*c≤(a+b+c-2)*expected a b c at hcrit
    rw [show a+b+c-2=L a b+c by omega] at hcrit
    simpa only [Nat.mul_comm (L a b+c) (expected a b c)] using hcrit
  exact ⟨u,q,v,t,⟨hR,hC,ht,hq0,hq1,hv,ha,hab,hrank,hL,hw,hsum,hcrit'⟩⟩


#print axioms g9_wide_rank_top_budget0534
end RectangularH3.Backwards107
