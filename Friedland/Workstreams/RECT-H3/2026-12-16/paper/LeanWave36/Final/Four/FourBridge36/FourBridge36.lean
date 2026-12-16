import PairComplete36

/-! The literal four-row grid gives the first-axis-four part of every
paper field without extra assumptions. No change to the target. -/
namespace RectangularH3.Four

theorem all_four {b c : ℕ} (hs : Strict 4 b c) : SpanAt 4 b c := by
  obtain ⟨x,y,z,h⟩ := Jet.four_complete b c hs
  exact ⟨fun i j => ((x i j).val : ℂ), fun i j => ((y i j).val : ℂ),
    fun i j => ((z i j).val : ℂ),h⟩

theorem field_iff (p : ℕ → ℕ → ℕ → Prop) :
    (∀ {a b c : ℕ}, Strict a b c → p a b c → SpanAt a b c) ↔
    (∀ {a b c : ℕ}, Strict a b c → 5≤a → p a b c → SpanAt a b c) := by
  refine ⟨fun h {_ _ _} hs _ => h hs,?_⟩
  intro h a b c hs hp
  rcases Nat.eq_or_lt_of_le hs.first with he|ha
  · subst a
    exact all_four hs
  · exact h hs ha hp

theorem firstAxes_iff :
    (∀ {a b c : ℕ}, Strict a b c → a≤12 → SpanAt a b c) ↔
    (∀ {a b c : ℕ}, Strict a b c → 5≤a → a≤12 → SpanAt a b c) :=
  field_iff (fun a _ _ => a≤12)

theorem remaining_exact : H3Exact ↔
    ∀ a b c : ℕ, Strict a b c → 5≤a → GridSpan a b c (expected a b c) := by
  rw [exact_iff_grid]
  refine ⟨fun h a b c hs _ => h a b c hs,?_⟩
  intro h a b c hs
  rcases Nat.eq_or_lt_of_le hs.first with he|ha
  · subst a
    exact Jet.four_complete b c hs
  · exact h a b c hs ha

#print axioms all_four
#print axioms field_iff
#print axioms firstAxes_iff
#print axioms remaining_exact
end RectangularH3.Four
