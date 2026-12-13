import VariableWidth
import OpenCheck
namespace RectOfficial
open ResearchVerification.Friedland.RectH2
theorem exact_iff : H2 ↔ VariableWidth.Remaining := by
  rw [exact_statement]
  exact VariableWidth.iff_remaining

theorem from_counts (b c a g u d n : ℕ) (cnt : Fin u → ℕ)
    (ha : 0<a) (hg : 0<g) (hn : 1≤n) (h : ∀ i,cnt i≤n)
    (hb : b=3*a+g) (hc : c=3*u+d)
    (hq : expected b c=5*a+2*g) (hp : expected b c=4*u+d)
    (hleft : a*(n-1)≤g*2) (hd : (∑ i,cnt i)≤d)
    (hr : a*d≤(∑ i,min g (a*cnt i))+expected b c) :
    BoundedWitness b c (expected b c) := by
  apply bounded_of_complex
  apply OrderedPathWitness.full_owner_witness
  exact JointWitness.of_slot_data a g u d _ _ _ _ le_rfl hq hb hp hc
    (PoleCompression.slots_variable a g u d n cnt ha hg hn h hleft hd (hp ▸ hr))

theorem covered (b c : ℕ) (hb : 5≤b) (hs : b<c) (hc : c<2*(b-1))
    (h : b≤33 ∨ (b≤41 ∧ ¬VariableWidth.Hard b c) ∨ (2*b-c)^2≤4*expected b c ∨
      (3*(c-b)+1)*(c-b-1)<4*b+12 ∨ VariableWidth.Covered b c) :
    BoundedWitness b c (expected b c) := by
  by_cases he : c=b+1
  · subst c;exact bounded_of_complex (AdjacentWidth.adjacent_complex b (by omega))
  rcases h with h|⟨h₁,h₂⟩|h|h|h|h|h|h
  · exact VariableWidth.to33 b c hb hs hc h
  · exact VariableWidth.through41 b c hb hs hc h₁ h₂
  · exact SlotWidth.upper b c hb hs hc h
  · exact GapBound.wide b c hb hs hc h
  · exact GapBound.by_test b c hb (by omega) hc h
  · exact SlotWidth.by_test b c h
  · exact OuterRange.by_test b c h
  · exact VariableWidth.by_test b c h
end RectOfficial
