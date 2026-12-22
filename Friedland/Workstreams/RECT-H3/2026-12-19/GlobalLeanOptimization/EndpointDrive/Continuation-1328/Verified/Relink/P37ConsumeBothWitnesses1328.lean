import P38D2G9Disjoint1300

namespace RectangularH3.Backwards107

/-- The exact final consumer, before the P37 object closure is connected.
No geometric input remains; the hypothesis is the old official equivalence. -/
theorem official_consume_d2_or_g9_even_wide_1328 {P : Scope}
    (hP : H3Exact ↔ Ends P) :
    H3Exact ↔ Ends (afterHit P d2OrG9EvenWideHit1300) :=
  hP.trans ((all_iff_ends.symm.trans
    (afterHit_iff valid_d2_or_g9_even_wide_1300)).trans all_iff_ends)

/-- The same result in the two-stage form expected by the original P38
consumer, without requiring its additional intermediate object. -/
theorem official_consume_d2_then_g9_even_wide_1328 {P : Scope}
    (hP : H3Exact ↔ Ends P) :
    H3Exact ↔ Ends
      (afterHit (afterHit P fixedD242772Hit0203) thirdG9EvenWideHitP371300) := by
  rw [after_d2_and_g9_eq_union1300]
  exact official_consume_d2_or_g9_even_wide_1328 hP

/-- No child Cap hypothesis: membership already carries the ancestor Cap.
The input is precisely the established P37 second-deficit classifier. -/
theorem no_second_deficit_after_d2_or_g9_1328 {P : Scope}
    (hclass : ∀ {a b c : ℕ},
      Strict a b c ∧ P a b c ∧ Cap P a b c ∧ deficit a b c = L a b + 2 →
        (a,b,c) = (4,27,72))
    {a b c : ℕ} (hs : Strict a b c) (hp : afterHit P d2OrG9EvenWideHit1300 a b c)
    (he : deficit a b c = L a b + 2) : False :=
  hp.2.2 (Or.inl (hclass ⟨hs,hp.1,hp.2.1,he⟩))

end RectangularH3.Backwards107
