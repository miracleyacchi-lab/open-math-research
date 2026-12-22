import G9RankTopBudget0534
import G9EvenFullRosterGrid0615

namespace RectangularH3.Backwards107

/-- Exact-divisible roster: the former special slot is a full donor.
The other full donors remain in the identical native physical stock. -/
theorem g9_rank_top_full_roster0615 {l c t R E : ℕ}
    (ht : 6≤t) (hw : 4*t≤l) (hc : l≤c)
    (hE : E=t*(l-t+1)) (hlo : c*E≤R*l) (hhi : R*l<(c+1)*E)
    (hrem : (R-c)%(t-1)=0) :
    ∃ u v : ℕ, R=u+t+v*t ∧ c=u+1+v ∧ l-t≤v+1 := by
  obtain ⟨hRlo,hRhi⟩ := g9_rank_top_donor_bounds0534 ht hw hc hE hlo hhi
  let w := (R-c)/(t-1)
  let v := w-1
  let u := c-w
  have hp : 0<t-1 := by omega
  have hwlo : l-t≤w := (Nat.le_div_iff_mul_le hp).mpr (by
    rw [Nat.mul_comm]; omega)
  have hcR : R-c<c*(t-1) := by
    have htEq : t*c=c*(t-1)+c := by
      calc
        t*c=c*(t-1+1) := by rw [Nat.sub_add_cancel (by omega : 1≤t),Nat.mul_comm]
        _=c*(t-1)+c := by ring
    omega
  have hwc : w<c := (Nat.div_lt_iff_lt_mul hp).mpr hcR
  have hdiv : (t-1)*w=R-c := by
    have h := Nat.mod_add_div (R-c) (t-1)
    change (R-c)%(t-1)+(t-1)*w=R-c at h
    simpa [hrem] using h
  have hv : v+1=w := by dsimp [v]; omega
  have hwt : w*t=w*(t-1)+w := by
    calc w*t=w*(t-1+1) := by rw [Nat.sub_add_cancel (by omega : 1≤t)]
      _ = w*(t-1)+w := by ring
  have hvt : w*t=v*t+t := by rw [←hv,Nat.add_mul,one_mul]
  have hcu : u+w=c := by dsimp [u]; omega
  rw [Nat.mul_comm (t-1) w] at hdiv
  exact ⟨u,v,by omega,by omega,by omega⟩

theorem g9_even_full_rank_top_grid0615 {a b c t : ℕ} (hs : Strict a b c)
    (htop : c=smallRankHigh0225 a b (expected a b c))
    (hc : L a b≤c) (ht : 6≤t) (ha : 2*t+1≤a)
    (hgap : deficit a b c=t*(L a b-t+1))
    (hrem : (expected a b c-c)%(t-1)=0)
    (hEven : ((t-1)*(L a b-t))%2=0) : GridSpan a b c (expected a b c) := by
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
  obtain ⟨u,v,hR,hC,_⟩ := g9_rank_top_full_roster0615 ht hw hc hgap hlo hhi hrem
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
  exact ThirdG9.g9_even_full_roster_grid0615 hR hC ht ha hab hrank hL hw hsum hcrit' hEven

def thirdG9FullEvenRankTopHit0615 : Scope := fun a b c =>
  c=smallRankHigh0225 a b (expected a b c) ∧ L a b≤c ∧
    ∃ t, 6≤t ∧ 2*t+1≤a ∧ deficit a b c=t*(L a b-t+1) ∧
      (expected a b c-c)%(t-1)=0 ∧ ((t-1)*(L a b-t))%2=0

theorem valid_third_g9_full_even_rank_top0615 : Valid thirdG9FullEvenRankTopHit0615 := by
  rintro a b c hs ⟨htop,hc,t,ht,ha,hgap,hrem,hEven⟩
  exact g9_even_full_rank_top_grid0615 hs htop hc ht ha hgap hrem hEven

#print axioms g9_rank_top_full_roster0615
#print axioms g9_even_full_rank_top_grid0615
#print axioms valid_third_g9_full_even_rank_top0615
end RectangularH3.Backwards107
