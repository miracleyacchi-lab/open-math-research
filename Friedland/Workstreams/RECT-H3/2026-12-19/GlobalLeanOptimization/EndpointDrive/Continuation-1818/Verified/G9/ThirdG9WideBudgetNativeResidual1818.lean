import OfficialAfterP38WideG9Centered1571818
import ThirdG9WideBudgetExact1818

namespace RectangularH3.Backwards107

/-- Exact residual on the accepted CENTERED157 root. The P38 Cap is
retained in membership; the newest Cap condition, if also required
by Ends, is still the newest Cap and not redefined here. -/
theorem g9_wide_budget_native_scope_exact1818 {a b c : ℕ} (hs : Strict a b c) :
    scopeAfterP38WideG9Centered1571818 a b c ↔
      scopeAfterG29D2Both0203 a b c ∧ Cap scopeAfterG29D2Both0203 a b c ∧
        ¬thirdG9WideBudget1818 a b c ∧ ¬centered157Hit1818 a b c := by
  let P := scopeAfterG29D2Both0203
  let E := afterHit P thirdG9EvenWideHitP371300
  let O := afterHit E thirdG9OddWideHit1444
  let M := afterHit O thirdG9MixedHit1702
  change afterHit M centered157Hit1818 a b c ↔ _
  have hUnion := g9_wide_budget_union_exact1818 (a:=a) hs.ordered₂
  constructor
  · rintro ⟨⟨⟨⟨hp,hc,hE⟩,_,hO⟩,_,hM⟩,_,hC⟩
    refine ⟨hp,hc,?_,hC⟩
    exact fun hw => (hUnion.mpr hw).elim hE (fun h' => h'.elim hO hM)
  · rintro ⟨hp,hc,hW,hC⟩
    have hE : ¬thirdG9EvenWideHitP371300 a b c := fun h => hW (hUnion.mp (Or.inl h))
    have hO : ¬thirdG9OddWideHit1444 a b c := fun h => hW (hUnion.mp (Or.inr (Or.inl h)))
    have hM : ¬thirdG9MixedHit1702 a b c := fun h => hW (hUnion.mp (Or.inr (Or.inr h)))
    have hcE : Cap E a b c := fun hu hn => hc hu hn.1
    have hcO : Cap O a b c := fun hu hn => hcE hu hn.1
    have hcM : Cap M a b c := fun hu hn => hcO hu hn.1
    exact ⟨⟨⟨⟨hp,hc,hE⟩,hcE,hO⟩,hcO,hM⟩,hcM,hC⟩

theorem no_wide_g9_budget_on_actual_residual1818 {a b c : ℕ}
    (hs : Strict a b c) (hp : scopeAfterP38WideG9Centered1571818 a b c) :
    ¬ thirdG9WideBudget1818 a b c :=
  ((g9_wide_budget_native_scope_exact1818 hs).mp hp).2.2.1

end RectangularH3.Backwards107
