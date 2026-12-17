import ThirdSupplement108

namespace RectangularH3.EarlyTransport46.ThirdSegment107

def separated (g h : Run) : Prop :=
  g.a≠h.a ∨ g.p≠h.p ∨ g.u<h.l ∨ h.u<g.l
instance (g h : Run) : Decidable (separated g h) := by unfold separated; infer_instance

private theorem no_overlap {g h : Run} {a b : ℕ}
    (hc : separated g h) (hg : hit a b g=true) (hh : hit a b h=true) : False := by
  obtain ⟨ha,hp,hl,hu⟩ := of_decide_eq_true hg
  obtain ⟨ha',hp',hl',hu'⟩ := of_decide_eq_true hh
  unfold separated at hc
  omega

def orderedBefore (g h : Run) : Prop :=
  g.a<h.a ∨ g.a=h.a ∧ (g.p<h.p ∨ g.p=h.p ∧ g.u<h.l)
instance (g h : Run) : Decidable (orderedBefore g h) := by unfold orderedBefore; infer_instance

private theorem ordered_separated {g h : Run} (ho : orderedBefore g h) : separated g h := by
  unfold orderedBefore at ho
  unfold separated
  omega

private theorem external_check :
    extraRows.all (fun e => runs.all (fun g => decide (separated e.extent g))) = true := by
  decide +kernel

theorem supplement_disjoint {a b : ℕ} (h : supplementHit a b=true) : covers a b=false := by
  have hn : ¬ covers a b=true := by
    intro hc
    obtain ⟨e,he,hp⟩ := List.any_eq_true.mp h
    obtain ⟨g,hg,ht⟩ := List.any_eq_true.mp hc
    have H := List.all_eq_true.mp external_check e he
    exact no_overlap (of_decide_eq_true (List.all_eq_true.mp H g hg)) hp ht
  cases h : covers a b
  · rfl
  · exact (hn h).elim

#print axioms supplement_disjoint
end RectangularH3.EarlyTransport46.ThirdSegment107
