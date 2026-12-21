import PencilMatchingThree2342
import PencilWideGate

namespace RectangularH3.ShortPencil.Wide

theorem grid_pencil_matching_budget_2342 {a b n r t u : ℕ}
    (ht : 3≤t) (ho : t%2=1) (ha : t≤a) (hab : a≤b)
    (hmark : n*t+3*u≤r) (hB : 2*(a*b)≤2*r+t*L a b)
    (huA : 2*u≤a) (hu : a*b≤r+u*L a b) :
    GridSpan a b (2*n+3) r := by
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
  have huc := Boundary.Matching.finite_budget huA (huA.trans hab) (by omega) hu
  simpa only [hA,show a+(2*m+k)=b by omega] using grid_pairs_matching_three_2342 hpos (n:=n)
    (by rwa [he]) hcost (by rwa [hA]) (by rw [hB']; omega) (by rwa [hB',hA])

def MixedThreeGate2342 (a b c r : ℕ) : Prop :=
  a≤b ∧ 3≤c ∧ c%2=1 ∧ ∃ t u : ℕ, 3≤t ∧ t%2=1 ∧ t≤a ∧
    (c-3)/2*t+3*u≤r ∧ 2*(a*b)≤2*r+t*L a b ∧ 2*u≤a ∧ a*b≤r+u*L a b

theorem grid_mixed_three_gate_2342 {a b c r : ℕ} (h : MixedThreeGate2342 a b c r) :
    GridSpan a b c r := by
  rcases h with ⟨hab,hc,ho,t,u,ht,hot,ha,hm,hb,huA,hu⟩
  have h := grid_pencil_matching_budget_2342 ht hot ha hab hm hb huA hu
  rwa [show 2*((c-3)/2)+3=c by omega] at h

theorem mixed_37_65_109_grid_2342 : GridSpan 37 65 109 1255 := by
  apply grid_mixed_three_gate_2342
  refine ⟨by decide,by decide,by decide,23,12,?_⟩
  decide +kernel

theorem mixed_18_23_28_grid_2342 : GridSpan 18 23 28 174 := by
  apply Boundary.Matching.swap_last
  apply grid_mixed_three_gate_2342
  refine ⟨by decide,by decide,by decide,15,8,?_⟩
  decide +kernel

#print axioms grid_mixed_three_gate_2342
#print axioms mixed_37_65_109_grid_2342
#print axioms mixed_18_23_28_grid_2342
end RectangularH3.ShortPencil.Wide
