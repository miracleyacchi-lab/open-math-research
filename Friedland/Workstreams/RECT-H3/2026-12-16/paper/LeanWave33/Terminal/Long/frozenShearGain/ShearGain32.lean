import ShearSelector32
import ShearBreak32

namespace RectangularH3.ShortPencil.Steiner.Directed

theorem long_gain32 {a b c k : ℕ} (ha : a=6*k+5) (hb : b=16*k+16) (hc : c=26*k+21) :
    4≤a ∧ a≤b ∧ b<c ∧ c<(a-1)*(b-1) ∧ L a b<c ∧ ¬Certified31 a b c ∧
    Certified32 a b c ∧ GridSpan a b c (expected a b c) := by
  obtain ⟨hA,hab,hbc,hu,hL,he,hr,hfail⟩ := Shear.perfect_core ha hb hc
  let q := 6*k+6
  have hcost : 3*(a*b)≤3*((2*k+2)*c)+q*L a b := by
    rw [he];unfold q;exact le_of_eq (by ring)
  have hm : c*q≤3*((2*k+2)*c) := by unfold q;exact le_of_eq (by ring)
  exact ⟨hA,hab,hbc,hu,hL,hfail,long_all32 hA hab hL hr.symm (by unfold q;omega : 3≤q)
    (.inr (by unfold q;omega)) hcost hm⟩

#print axioms long_gain32
end RectangularH3.ShortPencil.Steiner.Directed
