import FourGate30

namespace RectangularH3.ShortPencil.Steiner.Directed
open scoped Nat

def pairFourCheck (a b c r p z u v : ℕ) : Prop :=
  3≤p ∧ p≤a ∧ 2*(a*b)≤2*r+p*L a b ∧ c=2*u+4*v ∧ u*p+v*z≤r

def tripleFourCheck (a b c r q z u v : ℕ) : Prop :=
  3≤q ∧ q≤a ∧ 3*(a*b)≤3*r+q*L a b ∧ c=3*u+4*v ∧ u*q+v*z≤r

instance (a b c r p z u v : ℕ) : Decidable (pairFourCheck a b c r p z u v) := by
  unfold pairFourCheck; infer_instance
instance (a b c r q z u v : ℕ) : Decidable (tripleFourCheck a b c r q z u v) := by
  unfold tripleFourCheck; infer_instance

def withFour (a b c r p q z : ℕ) : Prop :=
  a≤b ∧ 7≤z ∧ z%4=3 ∧ z≤a ∧ 4*(a*b)≤4*r+z*L a b ∧
    (pairFourCheck a b c r p z ((c%4)/2) (c/4) ∨
     tripleFourCheck a b c r q z ((3*c)%4) ((c-3*((3*c)%4))/4) ∨
     tripleFourCheck a b c r q z ((c-4*(c%3))/3) (c%3))

instance (a b c r p q z : ℕ) : Decidable (withFour a b c r p q z) := by
  unfold withFour; infer_instance

def Mix30 (a b c r : ℕ) : Prop :=
  let E := a*b-r
  let p := max 3 ((2*E) ⌈/⌉ L a b)
  let q := max 3 ((3*E) ⌈/⌉ L a b)
  let z := 4*max 1 (((4*E) ⌈/⌉ L a b)/4)+3
  withFour a b c r p q z

instance (a b c r : ℕ) : Decidable (Mix30 a b c r) := by
  unfold Mix30; infer_instance

theorem withFour_grid {a b c r p q z : ℕ}
    (h : withFour a b c r p q z) : GridSpan a b c r := by
  obtain ⟨hab,hz,hz3,hza,hcost4,h⟩ := h
  have ht {u v : ℕ} (h : tripleFourCheck a b c r q z u v) : GridSpan a b c r := by
    obtain ⟨hq,hqa,hcost,hc,hm⟩ := h
    rw [hc]
    exact three_four hab hq hqa hz hz3 hza hcost hcost4 hm
  rcases h with h|h|h
  · obtain ⟨hp,hpa,hcost,hc,hm⟩ := h
    rw [hc]
    exact two_four hab hp hpa hz hz3 hza hcost hcost4 hm
  · exact ht h
  · exact ht h

theorem mix_grid30 {a b c r : ℕ} (h : Mix30 a b c r) : GridSpan a b c r := by
  unfold Mix30 at h
  dsimp only at h
  exact withFour_grid h

#print axioms withFour_grid
#print axioms mix_grid30
end RectangularH3.ShortPencil.Steiner.Directed
