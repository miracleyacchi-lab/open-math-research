import HigherStaticKInterval2123
import OfficialA17Next62018

namespace RectangularH3.Backwards107

/-- The full-domain rank plateau test survives every validated cut; it is
   not replaced by an after-cut successor test. -/
theorem p21_retains_cap_full_2123 {a b c : ℕ}
    (h : scopeAfterA17Next52018 a b c) : Cap full a b c := by
  repeat' first | exact h.2.1 | replace h := h.1

/-- Keep the exact predecessor and unchanged full-domain plateau cap. The two added cuts are presented arithmetically. -/
def p21IntegerResidual2123 (a b c : ℕ) : Prop :=
  Strict a b c ∧ scopeBeforeHigherStaticBudget2018 a b c ∧ Cap full a b c ∧
    ¬ higherStaticIntegerHit2123 a b c ∧ ¬ wingA17Next5Hit2018 a b c

theorem p21_strict_scope_cap_integer_iff_2123 {a b c : ℕ} :
    (Strict a b c ∧ scopeAfterA17Next52018 a b c ∧ Cap scopeAfterA17Next52018 a b c) ↔
    p21IntegerResidual2123 a b c := by
  constructor
  · rintro ⟨hs,hp,_⟩
    exact ⟨hs,hp.1.1,p21_retains_cap_full_2123 hp,
      fun hi => hp.1.2.2 ((higher_static_integer_hit_iff_2123 hs).mp hi),hp.2.2⟩
  · rintro ⟨hs,hp,hfull,hhi,hwing⟩
    have hn : ¬ higherStaticBudgetHit2018 a b c :=
      fun h => hhi ((higher_static_integer_hit_iff_2123 hs).mpr h)
    have hprev : scopeAfterHigherStaticBudget2018 a b c :=
      ⟨hp,fun hu _ => hfull hu trivial,hn⟩
    exact ⟨hs,⟨hprev,fun hu _ => hfull hu trivial,hwing⟩,fun hu _ => hfull hu trivial⟩

/-- The new arithmetic representation does not count as a fresh geometric
    exclusion: it gives exactly the same official obligation. -/
theorem official_p21_integer_residual_iff_2123 :
    H3Exact ↔ ∀ a b c, p21IntegerResidual2123 a b c → Goal a b c := by
  rw [official_after_a17_next5_2018]
  constructor
  · intro hh a b c hp
    obtain ⟨hs, hscope, hcap⟩ := p21_strict_scope_cap_integer_iff_2123.mpr hp
    exact hh a b c hs hscope hcap
  · intro hh a b c hs hscope hcap
    exact hh a b c (p21_strict_scope_cap_integer_iff_2123.mp ⟨hs,hscope,hcap⟩)

/-- A single further cut (in particular A17 next-six), when officially
    accepted, just adds its non-hit predicate to the exact P21 test. -/
theorem p21_after_hit_residual_iff_2123 {hit : Scope} {a b c : ℕ} :
    (Strict a b c ∧ afterHit scopeAfterA17Next52018 hit a b c ∧
      Cap (afterHit scopeAfterA17Next52018 hit) a b c) ↔
    p21IntegerResidual2123 a b c ∧ ¬hit a b c := by
  constructor
  · rintro ⟨hs,hp,_⟩
    exact ⟨p21_strict_scope_cap_integer_iff_2123.mp ⟨hs,hp.1,hp.2.1⟩,hp.2.2⟩
  · rintro ⟨h,hno⟩
    obtain ⟨hs,hp,hcap⟩ := p21_strict_scope_cap_integer_iff_2123.mpr h
    exact ⟨hs,⟨hp,hcap,hno⟩,fun hu hp' => hcap hu hp'.1⟩

/-- Specialization of the exact P21 residual map to the newly accepted
    P22 root. This is representation, not a further cut. -/
theorem p22_strict_scope_cap_integer_iff_2123 {a b c : ℕ} :
    (Strict a b c ∧ scopeAfterA17Next62018 a b c ∧ Cap scopeAfterA17Next62018 a b c) ↔
    p21IntegerResidual2123 a b c ∧ ¬wingA17Next6Hit2018 a b c :=
  p21_after_hit_residual_iff_2123

theorem official_p22_integer_residual_iff_2123 :
    H3Exact ↔ ∀ a b c,
      (p21IntegerResidual2123 a b c ∧ ¬wingA17Next6Hit2018 a b c) → Goal a b c := by
  rw [official_after_a17_next6_2018]
  constructor
  · intro hh a b c hp
    obtain ⟨hs,hscope,hcap⟩ := p22_strict_scope_cap_integer_iff_2123.mpr hp
    exact hh a b c hs hscope hcap
  · intro hh a b c hs hscope hcap
    exact hh a b c (p22_strict_scope_cap_integer_iff_2123.mp ⟨hs,hscope,hcap⟩)

#print axioms p22_strict_scope_cap_integer_iff_2123
#print axioms official_p22_integer_residual_iff_2123

#print axioms p21_after_hit_residual_iff_2123
#print axioms p21_retains_cap_full_2123
#print axioms p21_strict_scope_cap_integer_iff_2123
#print axioms official_p21_integer_residual_iff_2123
end RectangularH3.Backwards107
