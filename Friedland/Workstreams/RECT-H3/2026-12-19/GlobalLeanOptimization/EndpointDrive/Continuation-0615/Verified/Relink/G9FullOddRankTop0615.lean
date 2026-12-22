import G9FullRankTop0615
import G9OddFullRosterGrid0615

namespace RectangularH3.Backwards107

theorem g9_full_roster_normal_room0615 {l c t R E u v : ℕ}
    (ht : 6≤t) (hw : 4*t≤l) (hc : l≤c)
    (hE : E=t*(l-t+1)) (hhi : R*l<(c+1)*E)
    (hR : R=u+t+v*t) (hC : c=u+1+v) : 4≤u := by
  have hD : (l-t+1)+(t-1)=l := by omega
  have htD : t-1+1=t := by omega
  have hmul : R + u*(t-1)=t*c := by
    calc
      R+u*(t-1)=u+t+v*t+u*(t-1) := by rw [hR]
      _=u*(t-1+1)+t+v*t := by ring
      _=t*(u+1+v) := by rw [htD]; ring
      _=t*c := by rw [hC]
  by_contra! hu
  have hscale : u*(t-1)*l≤3*(t-1)*l :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have hcoeff : t+3*(t-1)≤t*(t-1) := by
    have h : 5≤t-1 := by omega
    have h' := Nat.mul_le_mul_right (t-1) (by omega : 5≤t)
    omega
  have hle : E≤t*l := by rw [hE]; exact Nat.mul_le_mul_left _ (by omega)
  have haux : E+3*(t-1)*l≤t*(t-1)*c := by
    calc E+3*(t-1)*l ≤ t*l+3*(t-1)*l := Nat.add_le_add_right hle _
      _=(t+3*(t-1))*l := by ring
      _≤(t*(t-1))*l := Nat.mul_le_mul_right _ hcoeff
      _≤t*(t-1)*c := Nat.mul_le_mul_left _ hc
  have hcEq : c*E+t*(t-1)*c=t*c*l := by
    rw [hE]
    calc c*(t*(l-t+1))+t*(t-1)*c = t*c*((l-t+1)+(t-1)) := by ring
      _=t*c*l := by rw [hD]
  have hrEq : R*l+u*(t-1)*l=t*c*l := by rw [←Nat.add_mul,hmul]
  have hhi' : R*l<c*E+E := by simpa [Nat.add_mul] using hhi
  omega

theorem g9_full_roster_odd_normal_even0615 {a b R u v t L : ℕ}
    (ht : 6≤t) (hL : L+2=a+b) (_hw : 4*t≤L)
    (hR : R=u+t+v*t) (hGap : R+t*(L-t+1)=a*b)
    (hOdd : ((t-1)*(L-t))%2=1) : u%2=0 := by
  rw [Nat.mul_mod] at hOdd
  have ht' : (t-1)%2=1 := by
    have h := Nat.mod_lt (t-1) (by decide : 0<2)
    by_contra! hh
    have hz : (t-1)%2=0 := by omega
    simp [hz] at hOdd
  have hLt : (L-t)%2=1 := by
    have h := Nat.mod_lt (L-t) (by decide : 0<2)
    by_contra! hh
    have hz : (L-t)%2=0 := by omega
    simp [hz] at hOdd
  have hte : t%2=0 := by omega
  have hLo : L%2=1 := by omega
  have hab : (a+b)%2=1 := by omega
  rw [Nat.add_mod] at hab
  have hab0 : (a*b)%2=0 := by
    rw [Nat.mul_mod]
    have ha := Nat.mod_lt a (by decide : 0<2)
    have hb := Nat.mod_lt b (by decide : 0<2)
    have h : a%2=0 ∨ b%2=0 := by omega
    rcases h with h|h <;> simp [h]
  have hE : (t*(L-t+1))%2=0 := by rw [Nat.mul_mod,hte]; simp
  have hR0 : R%2=0 := by
    have hh := congrArg (fun n : ℕ => n%2) hGap
    rw [Nat.add_mod,hE,hab0] at hh
    omega
  have hvt : (v*t)%2=0 := by rw [Nat.mul_mod,hte]; simp
  have hh := congrArg (fun n : ℕ => n%2) hR
  have ht0 : (u+t)%2=u%2 := by
    rw [Nat.add_mod,hte]
    simp
  rw [hR0,Nat.add_mod,hvt] at hh
  simpa [ht0] using hh.symm

/-- Remaining odd-cost full donors: the number of singleton receivers is even
by exact gap parity. True rank tops have room for at least two pairs. -/
theorem g9_odd_full_rank_top_grid0615 {a b c t : ℕ} (hs : Strict a b c)
    (htop : c=smallRankHigh0225 a b (expected a b c))
    (hc : L a b≤c) (ht : 6≤t) (ha : 2*t+1≤a)
    (hgap : deficit a b c=t*(L a b-t+1))
    (hrem : (expected a b c-c)%(t-1)=0)
    (hOdd : ((t-1)*(L a b-t))%2=1) : GridSpan a b c (expected a b c) := by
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
  have hu := g9_full_roster_normal_room0615 ht hw hc hgap hhi hR hC
  have huEven := g9_full_roster_odd_normal_even0615 ht hL hw hR hsum hOdd
  exact ThirdG9.g9_odd_full_roster_grid0615 hR hC ht ha hab hrank hL hw hsum hcrit' hOdd huEven (by omega)

def thirdG9FullRankTopHit0615 : Scope := fun a b c =>
  c=smallRankHigh0225 a b (expected a b c) ∧ L a b≤c ∧
    ∃ t, 6≤t ∧ 2*t+1≤a ∧ deficit a b c=t*(L a b-t+1) ∧
      (expected a b c-c)%(t-1)=0

theorem valid_third_g9_full_rank_top0615 : Valid thirdG9FullRankTopHit0615 := by
  rintro a b c hs ⟨htop,hc,t,ht,ha,hgap,hrem⟩
  by_cases hEven : ((t-1)*(L a b-t))%2=0
  · exact g9_even_full_rank_top_grid0615 hs htop hc ht ha hgap hrem hEven
  · exact g9_odd_full_rank_top_grid0615 hs htop hc ht ha hgap hrem (by omega)

#print axioms g9_full_roster_normal_room0615
#print axioms g9_full_roster_odd_normal_even0615
#print axioms g9_odd_full_rank_top_grid0615
#print axioms valid_third_g9_full_rank_top0615
end RectangularH3.Backwards107
