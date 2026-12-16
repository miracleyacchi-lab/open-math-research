import FoldComplete34

namespace RectangularH3.ShortPencil.Steiner.Directed

/-- The long-axis remainder test with the true critical ceiling. -/
def TripleTest34 (a b c : ℕ) : Prop :=
  let r := expected a b c
  3*(a*b*c)+(3*r%c)*L a b ≤ 3*(r*(c+L a b))

instance (a b c : ℕ) : Decidable (TripleTest34 a b c) := by
  unfold TripleTest34;infer_instance

theorem within_cap {a b c : ℕ} (h : Strict a b c) : c+L a b≤a*b := by
  obtain ⟨ha,hb,_,hc⟩ := h
  have e : a*b=Upper a b+L a b+1 := by
    unfold Upper
    have eq : L a b=(a-1)+(b-1) := by unfold L;omega
    rw [eq]
    have x : a=(a-1)+1 := by omega
    have y : b=(b-1)+1 := by omega
    generalize a-1=A at *
    generalize b-1=B at *
    rw [x,y]
    ring
  omega

def Remains34 (k : ℕ) := ∀ a b c, Strict a b c →
    ¬Certified33 a b c → (k≤a → L a b<c → ¬TripleTest34 a b c) →
      GridSpan a b c (expected a b c)

theorem remainder_iff34 {k : ℕ}
    (proof : ∀ a b c, Strict a b c → k≤a → L a b<c → TripleTest34 a b c →
      GridSpan a b c (expected a b c)) : H3Exact ↔ Remains34 k := by
  rw [exact_iff_grid]
  constructor
  · exact fun h a b c hS _ _ => h a b c hS
  intro g a b c hS
  by_cases cert : Certified33 a b c
  · exact certified_grid33 cert
  by_cases p : k≤a ∧ L a b<c ∧ TripleTest34 a b c
  · exact proof a b c hS p.1 p.2.1 p.2.2
  exact g a b c hS cert (fun ha hc h => p ⟨ha,hc,h⟩)

theorem official_folded_endpoint34 : H3Exact ↔ Remains34 6 :=
  remainder_iff34 (fun _ _ _ h ha hc t => quota34_grid ⟨ha,h.ordered₁,hc,within_cap h,t⟩)

#print axioms within_cap
#print axioms official_folded_endpoint34
end RectangularH3.ShortPencil.Steiner.Directed
