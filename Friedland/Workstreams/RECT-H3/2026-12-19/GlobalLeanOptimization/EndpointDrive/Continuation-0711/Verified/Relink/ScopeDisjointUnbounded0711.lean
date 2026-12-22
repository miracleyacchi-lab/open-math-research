import ScopeDirectLeaves0711
namespace RectangularH3.Backwards107

/-- Six disjoint-case obligations; the earlier overlapping low-deficit
points need only the smallDeficit input, never a second early proof. -/
def DirectDisjointUnboundedInputs0711 (Q : Scope) : Prop :=
  (∀ {a b c}, Strict a b c → Q a b c → c≤L a b+4 → 3*b<deficit a b c →
    GridSpan a b c (expected a b c)) ∧
  (∀ {a b c}, Strict a b c → Q a b c → deficit a b c≤3*b → GridSpan a b c (expected a b c)) ∧
  (∀ {a b c}, Strict a b c → Q a b c → L a b+5≤c → 3*b<deficit a b c →
    7≤a → a≤12 → GridSpan a b c (expected a b c)) ∧
  (∀ {a b c}, Strict a b c → Q a b c → L a b+5≤c → 3*b<deficit a b c →
    48≤a → GridSpan a b c (expected a b c)) ∧
  (∀ {a b c}, Strict a b c → Q a b c → L a b+5≤c → 3*b<deficit a b c →
    13≤a → a≤24 → 65≤b → GridSpan a b c (expected a b c)) ∧
  (∀ {a b c}, Strict a b c → Q a b c → L a b+5≤c → 3*b<deficit a b c →
    25≤a → a≤47 → 400*a≤b → GridSpan a b c (expected a b c))

theorem direct_disjoint_unbounded_iff0711 (Q : Scope) :
    DirectUnboundedInputs0711 Q ↔ DirectDisjointUnboundedInputs0711 Q := by
  constructor
  · rintro ⟨hE,hD,hF,hL,hW,hO⟩
    exact ⟨fun hs hg hc _=>hE hs hg hc,hD,hF,hL,hW,hO⟩
  · rintro ⟨hE,hD,hF,hL,hW,hO⟩
    refine ⟨?_,hD,hF,hL,hW,hO⟩
    intro a b c hs hg hc
    by_cases hd : deficit a b c≤3*b
    · exact hD hs hg hd
    · exact hE hs hg hc (by omega)

#print axioms direct_disjoint_unbounded_iff0711
end RectangularH3.Backwards107
