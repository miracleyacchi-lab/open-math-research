import P38BothHitWitness1300
import ThirdG9OddWideValid1444
import ThirdG9MixedValid1702

namespace RectangularH3.Backwards107

/-- Three wide G9 cuts after a fixed ancestor (e.g. native P38).
Every removal preserves the ancestor's Cap, not just the child's. -/
def thirdG9WideAllHit1818 : Scope := fun a b c =>
  thirdG9EvenWideHitP371300 a b c ∨
    thirdG9OddWideHit1444 a b c ∨ thirdG9MixedHit1702 a b c

def scopeAfterG9WideAll1818 (P : Scope) : Scope :=
  afterHit (afterHit (afterHit P thirdG9EvenWideHitP371300)
    thirdG9OddWideHit1444) thirdG9MixedHit1702

theorem valid_third_g9_wide_all1818 : Valid thirdG9WideAllHit1818 := by
  intro a b c hs h
  rcases h with he | ho | hm
  · exact valid_third_g9_even_wide_p37_1300 hs he
  · exact valid_third_g9_odd_wide1444 hs ho
  · exact valid_third_g9_mixed1702 hs hm

theorem after_g9_wide_all_ancestor1818 {P : Scope} {a b c : ℕ} :
    scopeAfterG9WideAll1818 P a b c ↔
      P a b c ∧ Cap P a b c ∧
        ¬thirdG9EvenWideHitP371300 a b c ∧
        ¬thirdG9OddWideHit1444 a b c ∧ ¬thirdG9MixedHit1702 a b c := by
  let PE := afterHit P thirdG9EvenWideHitP371300
  let PEO := afterHit PE thirdG9OddWideHit1444
  change afterHit PEO thirdG9MixedHit1702 a b c ↔ _
  constructor
  · rintro ⟨⟨⟨hp,hcap,he⟩,_,ho⟩,_,hm⟩
    exact ⟨hp,hcap,he,ho,hm⟩
  · rintro ⟨hp,hcap,he,ho,hm⟩
    have hcapE : Cap PE a b c := cap_afterHit_of_ancestor1300 hcap
    have hcapEO : Cap PEO a b c := cap_afterHit_of_ancestor1300 hcapE
    exact ⟨⟨⟨hp,hcap,he⟩,hcapE,ho⟩,hcapEO,hm⟩

theorem after_g9_wide_all_eq_union1818 (P : Scope) :
    scopeAfterG9WideAll1818 P = afterHit P thirdG9WideAllHit1818 := by
  funext a b c
  apply propext
  rw [after_g9_wide_all_ancestor1818]
  change (_ ∧ _ ∧ ¬_ ∧ ¬_ ∧ ¬_) ↔ (_ ∧ _ ∧ ¬ (_ ∨ _ ∨ _))
  exact ⟨fun ⟨hp,hc,he,ho,hm⟩ =>
      ⟨hp,hc,fun h => h.elim he (fun h' => h'.elim ho hm)⟩,
    fun ⟨hp,hc,h⟩ => ⟨hp,hc,fun h' => h (Or.inl h'),
      fun h' => h (Or.inr (Or.inl h')),fun h' => h (Or.inr (Or.inr h'))⟩⟩

/-- Actual geometric supply reduces Ends on the fixed ancestor.
This local theorem makes no claim that its ancestor is the official root. -/
theorem ends_after_g9_wide_all_local1818 (P : Scope) :
    Ends P ↔ Ends (scopeAfterG9WideAll1818 P) := by
  rw [after_g9_wide_all_eq_union1818]
  exact all_iff_ends.symm.trans ((afterHit_iff valid_third_g9_wide_all1818).trans all_iff_ends)

end RectangularH3.Backwards107
