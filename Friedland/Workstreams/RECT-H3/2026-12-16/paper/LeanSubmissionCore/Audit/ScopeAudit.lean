import SubmissionScope
import H3WaveFive
import RedundantRoutes

/-! Verification-only: the submission-shaped entry does not import this file.
Each removed gate is proved redundant, not merely omitted from testing. -/
namespace RectangularH3.Submission
open scoped Nat

theorem same_residual {a b c : ℕ} (hs : Strict a b c) :
    Residual a b c ↔ NeedsWaveFive a b c := by
  constructor
  · intro h
    have hwidth : 8<b := by
      by_contra! hb
      exact h.notFiniteScope (Or.inl ⟨by omega,by omega⟩)
    have hbase : NeedsRefinedH3 a b c :=
      ⟨by omega,by have := h.pastNodal; omega,h.pastSlice,h.notFourShort,
        fun he => (h.notDiagonal he).elim⟩
    have hd : NeedsWaveThree a b c :=
      ⟨⟨⟨hbase,h.pastNodal⟩,h.notDiagonal⟩,by omega,by omega⟩
    have hp : NeedsAfterPencils a b c :=
      ⟨hd,fun hh => h.notEvenBudget hh.1 hh.2.1⟩
    have hw4 : NeedsWaveFour a b c := by
      refine ⟨hp,?_,?_,h.notDivisibleBand,?_,h.notLayered⟩
      · intro hh
        rcases hh with ⟨_,hb⟩ | ⟨_,hb,_⟩ <;> omega
      · exact fun hh => h.notMixedPencil (old_pencil_subsumed hs h.pastNodal hh)
      · exact fun hh => h.notLayered (primary_implies_layered hh)
    have ho : ¬ CoveredLowerAtlas a b c := by
      rintro ⟨ha,ha',hb,hl,hu,hdiv,_⟩
      exact h.notLowerDivisible ⟨ha,ha',hb,hl,hu,hdiv⟩
    refine ⟨⟨⟨hw4,h.notEvenBudget⟩,hwidth,ho⟩,h.notLowerDivisible,h.notMixedPencil,?_,
      h.notOddBudget,h.notShortEasy,h.notShift⟩
    rintro (⟨ha,rfl⟩ | ⟨rfl,rfl,hl,hu⟩)
    · exact h.notFiniteScope (Or.inl ⟨le_rfl,fun _ => ha⟩)
    · exact h.notFiniteScope (Or.inr ⟨rfl,rfl,hl,hu⟩)
  · rintro ⟨⟨⟨⟨⟨hw3,_⟩,_,_,hband,_,hlayer⟩,he⟩,hwidth,_⟩,hlow,hp,hfin,ho,hs',hshift⟩
    obtain ⟨⟨⟨hbase,hn⟩,hd⟩,_,_⟩ := hw3
    have hf : ¬ FiniteScope a b c := by
      rintro (⟨hb,hlim⟩ | ⟨rfl,rfl,hl,hu⟩)
      · have : b=9 := by omega
        exact hfin (Or.inl ⟨hlim this,this⟩)
      · exact hfin (Or.inr ⟨rfl,rfl,hl,hu⟩)
    exact ⟨hn,hd,hbase.2.2.1,hbase.2.2.2.1,hf,he,ho,hp,hband,hlow,hlayer,hshift,hs'⟩

#print axioms same_residual
end RectangularH3.Submission
