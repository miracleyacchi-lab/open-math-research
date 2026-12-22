import P38D2ValidRelink1237
import P38AncestorCapOrder1300
import ThirdG9EvenWideValidP371300

namespace RectangularH3.Backwards107

def d2OrG9EvenWideHit1300 : Scope := fun a b c =>
  fixedD242772Hit0203 a b c ∨ thirdG9EvenWideHitP371300 a b c

/-- Consume both independently accepted geometric witnesses under one
    selected Coverage, without assuming any additional witness. -/
theorem valid_d2_or_g9_even_wide_1300 : Valid d2OrG9EvenWideHit1300 := by
  intro a b c hs h
  rcases h with hd | hg
  · exact valid_fixed_d2_42772_0203 hs hd
  · exact valid_third_g9_even_wide_p37_1300 hs hg

/-- The one-shot and two-stage cuts have literally the same live predicate
    and keep the ancestor Cap condition. This assertion is about the
    input to Ends, not acceptance of a cumulative official theorem. -/
theorem after_d2_and_g9_eq_union1300 (P : Scope) :
    afterHit (afterHit P fixedD242772Hit0203) thirdG9EvenWideHitP371300 =
      afterHit P d2OrG9EvenWideHit1300 := by
  funext a b c
  apply propext
  rw [afterHit_twice_iff_ancestor1300]
  change (_ ∧ _ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ ¬ (_ ∨ _))
  exact ⟨fun ⟨hp,hc,hd,hg⟩ => ⟨hp,hc,fun h => h.elim hd hg⟩,
    fun ⟨hp,hc,h⟩ => ⟨hp,hc,fun hd => h (Or.inl hd),fun hg => h (Or.inr hg)⟩⟩

end RectangularH3.Backwards107
