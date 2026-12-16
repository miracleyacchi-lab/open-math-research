import WideRays33
import OddParams29

namespace RectangularH3.Four.Bins.Shape.Opposite.Asym

/-- A genuinely paired infinite family closes by the exact price ray.
No paired conormal detection hypothesis is invoked. -/
theorem paired_ray34 (j : ℕ) (hj : 1≤j) :
    let b := 30*j+3
    let c := 42*j+7
    Strict 4 b c ∧ Paired b c ∧ GridSpan 4 b c (expected 4 b c) := by
  intro b c
  have H := Wide29.perfect_rays (m:=2) (by omega) 1 (2*j-1)
  dsimp only at H
  have hB : 3*(5*(2*j-1+1)+1)=b := by unfold b; omega
  have hC : 7*(3*(2*j-1+1)+1)=c := by unfold c; omega
  have hR : 7*(5*(2*j-1+1)+1)=70*j+7 := by omega
  change Strict 4 (3*(5*(2*j-1+1)+1)) (7*(3*(2*j-1+1)+1)) ∧
    expected 4 (3*(5*(2*j-1+1)+1)) (7*(3*(2*j-1+1)+1))=7*(5*(2*j-1+1)+1) ∧
    _ ∧ _ at H
  rw [hB,hC,hR] at H
  obtain ⟨hs,hr,_,hg⟩ := H
  refine ⟨hs,?_,grid_of_complex hg⟩
  refine ⟨5*j,25*j+2,7*j+3,4*j,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals unfold b c at *
  all_goals try omega
  · ring
  · rw [show (25*j+2)+1=25*j+3 by omega,show (7*j+3)+1=7*j+4 by omega]
    have he : (25*j+3)*(7*j+4)+4*j=(5*j+3)*(30*j+3+5*j+1) := by ring
    exact he.le

#print axioms paired_ray34
end RectangularH3.Four.Bins.Shape.Opposite.Asym
