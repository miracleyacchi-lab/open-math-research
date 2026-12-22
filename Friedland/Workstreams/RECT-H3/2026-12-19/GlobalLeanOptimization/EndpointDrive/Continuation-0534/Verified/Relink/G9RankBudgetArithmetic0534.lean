import ThirdG9WideBudgetExact1818

namespace RectangularH3.Backwards107

/-- The rank-top inequality supplies the full donor count and the
nonnegative singletons whenever the exact gap has its original wide
parameter. This is ordinary integer arithmetic, not a rank computation. -/
theorem g9_rank_top_donor_bounds0534 {l c t R E : ℕ}
    (ht : 6≤t) (hw : 4*t≤l) (hc : l≤c)
    (hE : E=t*(l-t+1))
    (hlo : c*E≤R*l) (hhi : R*l<(c+1)*E) :
    c+(t-1)*(l-t)≤R ∧ R<t*c := by
  have hT : t-1+1=t := by omega
  have hD : l-t+1+(t-1)=l := by omega
  have hL : 0<l := by omega
  have hE' : E=l+(t-1)*(l-t) := by
    calc
      E = t*(l-t+1) := hE
      _ = t*(l-t)+t := by ring
      _ = (t-1+1)*(l-t)+t := by rw [hT]
      _ = (t-1)*(l-t)+((l-t)+t) := by ring
      _ = l+(t-1)*(l-t) := by rw [Nat.sub_add_cancel (by omega : t≤l)]; ring
  have hlow : (c+(t-1)*(l-t))*l≤R*l := by
    calc
      (c+(t-1)*(l-t))*l = c*l+l*((t-1)*(l-t)) := by ring
      _ ≤ c*l+c*((t-1)*(l-t)) := Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _
      _ = c*E := by rw [hE']; ring
      _ ≤ R*l := hlo
  have hDle : l-t+1≤c*(t-1) := by
    have hlc : l-t+1≤c := by omega
    exact hlc.trans (by simpa using Nat.mul_le_mul_left c (by omega : 1≤t-1))
  have hprod : (c+1)*(l-t+1)≤c*l := by
    calc
      (c+1)*(l-t+1)=c*(l-t+1)+(l-t+1) := by ring
      _ ≤ c*(l-t+1)+c*(t-1) := Nat.add_le_add_left hDle _
      _ = c*l := by rw [←Nat.mul_add,hD]
  have hhigh : R*l<(t*c)*l := hhi.trans_le (by
    rw [hE,show (c+1)*(t*(l-t+1))=t*((c+1)*(l-t+1)) by ring,
      show t*c*l=t*(c*l) by ring]
    exact Nat.mul_le_mul_left t hprod)
  exact ⟨Nat.le_of_mul_le_mul_right hlow hL,
    lt_of_not_ge (fun h => (not_le_of_gt hhigh) (Nat.mul_le_mul_right _ h))⟩

theorem g9_rank_top_donor_roster0534 {l c t R E : ℕ}
    (ht : 6≤t) (hw : 4*t≤l) (hc : l≤c)
    (hE : E=t*(l-t+1)) (hlo : c*E≤R*l) (hhi : R*l<(c+1)*E)
    (hrem : (R-c)%(t-1)≠0) :
    ∃ u q v : ℕ, R=u+(t-q)+v*t ∧ c=u+1+v ∧
      1≤q ∧ q≤t-2 ∧ (l-t+1)/2≤v := by
  obtain ⟨hRlo,hRhi⟩ := g9_rank_top_donor_bounds0534 ht hw hc hE hlo hhi
  let v := (R-c)/(t-1)
  let s := (R-c)%(t-1)
  let q := t-1-s
  let u := c-1-v
  have hp : 0<t-1 := by omega
  have hT : t-1+1=t := by omega
  have hs0 : 0<s := by dsimp [s]; omega
  have hs1 : s<t-1 := Nat.mod_lt _ hp
  have hq0 : 1≤q := by dsimp [q]; omega
  have hq1 : q≤t-2 := by dsimp [q]; omega
  have hvs : l-t≤v := (Nat.le_div_iff_mul_le hp).mpr (by
    rw [Nat.mul_comm]; omega)
  have hcR : R-c<c*(t-1) := by
    have htEq : t*c=c*(t-1)+c := by
      calc
        t*c=c*(t-1+1) := by rw [hT,Nat.mul_comm]
        _=c*(t-1)+c := by ring
    omega
  have hvc : v<c := (Nat.div_lt_iff_lt_mul hp).mpr hcR
  have hcu : c=u+1+v := by dsimp [u]; omega
  have hdiv : s+(t-1)*v=R-c := Nat.mod_add_div _ _
  have htv : v*t=v*(t-1)+v := by
    calc
      v*t=v*(t-1+1) := by rw [hT]
      _=v*(t-1)+v := by ring
  refine ⟨u,q,v,?_,hcu,hq0,hq1,?_⟩
  · rw [htv,Nat.mul_comm v (t-1)]
    have hqs : q+s=t-1 := by dsimp [q]; omega
    omega
  · have hlt : 1≤l-t := by omega
    have hh : (l-t+1)/2≤l-t := by omega
    exact hh.trans hvs

#print axioms g9_rank_top_donor_bounds0534
#print axioms g9_rank_top_donor_roster0534
end RectangularH3.Backwards107
