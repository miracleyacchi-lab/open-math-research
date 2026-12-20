import ThirdArchiveWithResidualNext

namespace RectangularH3.Backwards107
open EarlyTransport46

/-- Uncovered third cells must preserve both caps: the one already included
in the active input, and the one obtained after removing covered cells. -/
theorem third_archive_need_all_alloc_iff_next {P K : Scope} {a b : ℕ} :
    let c := a+b+1
    let R := thirdArchiveExactAllAllocResidualNext P K
    Need R a b c ↔
      Strict a b c ∧ P a b c ∧ Cap P a b c ∧
      ThirdLeft107 ThirdArchiveActualHitAllAllocNext a b ∧
      ¬ historical K a b c ∧ Cap R a b c ∧ ThirdTail107 a b := by
  dsimp only
  constructor
  · intro h
    obtain ⟨hp,hc,hno⟩ := h.active
    have hl : ThirdLeft107 ThirdArchiveActualHitAllAllocNext a b := by
      by_contra hn
      exact hno (.inl ⟨rfl,hn⟩)
    exact ⟨h.strict,hp,hc,hl,(fun hh => hno (.inr hh)),h.cap,h.third rfl⟩
  · rintro ⟨hs,hp,hc,hl,hh,hr,ht⟩
    refine ⟨hs,⟨hp,hc,?_⟩,hr,fun _ => ht⟩
    rintro (⟨_,hn⟩|hx)
    · exact hn hl
    · exact hh hx

#print axioms third_archive_need_all_alloc_iff_next
end RectangularH3.Backwards107
