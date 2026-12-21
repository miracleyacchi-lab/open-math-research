import PencilOddOneSlice2320
import PencilWideGate

namespace RectangularH3.ShortPencil.Wide

theorem grid_odd_one_budget_2320 {a b n r t u : ℕ}
    (ht : 3≤t) (ho : t%2=1) (ha : t≤a) (hab : a≤b)
    (hmark : n*t+u≤r) (hB : 2*(a*b)≤2*r+t*L a b)
    (huA : u≤a) (hu : (a-u)*(b-u)≤r-u) :
    GridSpan a b (2*n+1) r := by
  let s := t/2
  let d := a-t
  let m := (b-a)/2
  let k := (b-a)%2
  have he : 2*s+1=t := by dsimp [s]; omega
  have hA : 2*s+1+d=a := by dsimp [d]; omega
  have hB' : 2*s+1+d+(2*m+k)=b := by dsimp [m,k]; omega
  have hk : k≤1 := by dsimp [k]; omega
  have hpos : 0<s := by dsimp [s]; omega
  have cost : 2*(need s d m k + t)+t*L a b = 2*(a*b)+k := by
    have hL : L a b=2*s+d+(2*s+d)+(2*m+k) := by unfold L; omega
    rw [hL,← he,← hA,← hB']
    unfold need
    ring
  have hcost : need s d m k ≤ r-(2*s+1) := by omega
  simpa only [hA,show a+(2*m+k)=b by omega] using grid_pairs_one_2320 hpos (n:=n)
    (by rwa [he]) hcost (by rwa [hA]) (by rw [hB']; omega) (by rwa [hB',hA])

/-- Exact sufficient conditions on the *original* pooled label set. -/
def OddGate2320 (a b c r : ℕ) : Prop :=
  a≤b ∧ c%2=1 ∧ ∃ t u : ℕ, 3≤t ∧ t%2=1 ∧ t≤a ∧
    c/2*t+u≤r ∧ 2*(a*b)≤2*r+t*L a b ∧ u≤a ∧ (a-u)*(b-u)≤r-u

theorem grid_odd_gate_2320 {a b c r : ℕ} (h : OddGate2320 a b c r) :
    GridSpan a b c r := by
  rcases h with ⟨hab,hc,t,u,ht,ho,ha,hm,hb,huA,hu⟩
  have h := grid_odd_one_budget_2320 ht ho ha hab hm hb huA hu
  rwa [show 2*(c/2)+1=c by omega] at h

theorem odd_25_25_91_grid_2320 : GridSpan 25 25 91 410 := by
  apply grid_odd_gate_2320
  refine ⟨by decide,by decide,9,5,?_⟩
  decide +kernel

theorem odd_25_26_69_grid_2320 : GridSpan 25 26 69 381 := by
  apply grid_odd_gate_2320
  refine ⟨by decide,by decide,11,7,?_⟩
  decide +kernel

#print axioms grid_odd_gate_2320
#print axioms odd_25_25_91_grid_2320
#print axioms odd_25_26_69_grid_2320
end RectangularH3.ShortPencil.Wide
