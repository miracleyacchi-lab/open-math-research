import SubmissionWave9

namespace RectangularH3.SubmissionWave11

theorem beyond_nine {a b c : ℕ} (hs : Strict a b c)
    (hr : SubmissionWave9.Residual a b c) : 10≤b := by
  by_contra! hb
  have hp := hr.toPrevious9.toPrevious
  have h₀ := hp.toResidual
  have hl := hs.ordered₁
  by_cases h9 : b=9
  · subst b
    rcases (show a≤6 ∨ a=7 ∨ a=8 ∨ a=9 by omega) with hn | rfl | rfl | rfl
    · exact h₀.notFiniteScope (Or.inl ⟨by omega,fun _ => hn⟩)
    · exact hp.finite ⟨rfl,Or.inl rfl⟩
    · have hc₀ : 9<c := hs.ordered₂
      have hc₁ : c<56 := hs.upper
      exact hp.finite ⟨rfl,Or.inr (Or.inl ⟨rfl,by omega,by omega⟩)⟩
    · exact hr.notSquareNine ⟨rfl,rfl⟩
  · exact h₀.notFiniteScope (Or.inl ⟨by omega,fun h => False.elim (h9 h)⟩)

theorem nondivisible_if_long {a b c : ℕ} (hr : SubmissionWave9.Residual a b c)
    (hc : L a b≤c) :
    ¬ a ∣ expected a b c ∧ ¬ b ∣ expected a b c := by
  constructor <;> intro hd
  · exact hr.notDivisibleLong ⟨hc,Or.inl hd⟩
  · exact hr.notDivisibleLong ⟨hc,Or.inr hd⟩

abbrev SecondLayer : Prop :=
  ∀ a b c, Strict a b c → deficit a b c=L a b+2 → GridSpan a b c (expected a b c)

abbrev ShortLow : Prop :=
  ∀ a b c, a≤5 → Strict a b c → c≤L a b → GridSpan a b c (expected a b c)

structure Residual (a b c : ℕ) : Prop extends toPrevious11 : SubmissionWave9.Residual a b c where
  width : 10≤b
  deficitFloor : L a b+3≤deficit a b c
  shortLarge : c≤L a b → 6≤a

abbrev Remaining : Prop :=
  ∀ a b c, Strict a b c → Residual a b c → GridSpan a b c (expected a b c)

/-- Only use after the second-deficit certificate is supplied. The
additional conditions exclude already proved branches with no kernel
replay of the finite atlas. -/
theorem exact_iff_remaining (hF : SubmissionWave7.FiniteCertificate)
    (hS : SubmissionWave7.ShortCertificate) (hA : SubmissionWave8.AddedCertificate)
    (hO : SubmissionWave8.OddCertificate) (hU : SubmissionWave8.UniformCertificate)
    (hL : SubmissionWave9.Cert SubmissionWave9.DivisibleLong)
    (h9 : SubmissionWave9.Cert (fun a b _ => SubmissionWave9.SquareNine a b))
    (h4 : SubmissionWave9.Cert SubmissionWave9.FourSecondCovered)
    (hLow : ShortLow) (hSecond : SecondLayer) : H3Exact ↔ Remaining := by
  constructor
  · intro H a b c hs _
    exact exact_iff_grid.mp H a b c hs
  · intro H
    apply (SubmissionWave9.exact_iff_remaining hF hS hA hO hU hL h9 h4).mpr
    intro a b c hs hp
    by_cases hE : deficit a b c=L a b+2
    · exact hSecond a b c hs hE
    by_cases hc : c≤L a b ∧ a≤5
    · exact hLow a b c hc.2 hs hc.1
    have hbase := hp.toPrevious9.toPrevious.toResidual.pastNodal
    exact H a b c hs ⟨hp,beyond_nine hs hp,by omega,
      fun hq => by by_contra! hn; exact hc ⟨hq,by omega⟩⟩

#print axioms beyond_nine
#print axioms exact_iff_remaining
end RectangularH3.SubmissionWave11
