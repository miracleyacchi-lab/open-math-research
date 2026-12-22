import P38ScopeInterfaceRelink1237

namespace RectangularH3.Backwards107

/-- A Cap witnessed against an ancestor still holds after excluding any hit. -/
theorem cap_afterHit_of_ancestor1300 {P H : Scope} {a b c : ℕ}
    (hc : Cap P a b c) : Cap (afterHit P H) a b c := by
  intro hupper hnext
  exact hc hupper hnext.1

/-- The second stored Cap is supplied by the first one, not dropped by
    changing the rank or redefining Cap. -/
theorem afterHit_twice_iff_ancestor1300 {P H J : Scope} {a b c : ℕ} :
    afterHit (afterHit P H) J a b c ↔
      P a b c ∧ Cap P a b c ∧ ¬ H a b c ∧ ¬ J a b c := by
  constructor
  · rintro ⟨⟨hp,hc,hH⟩,_,hJ⟩
    exact ⟨hp,hc,hH,hJ⟩
  · rintro ⟨hp,hc,hH,hJ⟩
    exact ⟨⟨hp,hc,hH⟩,cap_afterHit_of_ancestor1300 hc,hJ⟩

/-- Both cumulative orderings have the very same predicate, including the
    ancestor Cap, hence also the same final Ends-obligation. -/
theorem afterHit_twice_swap1300 (P H J : Scope) :
    afterHit (afterHit P H) J = afterHit (afterHit P J) H := by
  funext a b c
  apply propext
  rw [afterHit_twice_iff_ancestor1300,afterHit_twice_iff_ancestor1300]
  exact ⟨fun ⟨hp,hc,hH,hJ⟩ => ⟨hp,hc,hJ,hH⟩,
    fun ⟨hp,hc,hJ,hH⟩ => ⟨hp,hc,hH,hJ⟩⟩

#print axioms cap_afterHit_of_ancestor1300
#print axioms afterHit_twice_iff_ancestor1300
#print axioms afterHit_twice_swap1300

end RectangularH3.Backwards107
