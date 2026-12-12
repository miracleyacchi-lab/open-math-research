import ResearchVerification.Friedland.RectH2.NarrowStrip
import ResearchVerification.Friedland.RectH2.SecondaryArithmetic
import ResearchVerification.Friedland.RectH2.SupportedGluing

/-! Exact interface to the remaining geometric parts of the canonical
paper, and the already explicit final assembly. This theorem is
conditional on those particular paper lemmas, not an unconditional
solution of H2. No instance or axiom of PaperGates is supplied. -/
namespace ResearchVerification.Friedland.RectH2.PaperAssembly

open LocalParameters PartialTangent

structure PaperGates : Prop where
  /-- Pinned f1228468 §5, including the adjacent-width theorem. -/
  outside : ∀ b c : ℕ, 5 ≤ b → b < c → c < 2*(b-1) →
    ¬ (26*b < 15*expected b c ∧ 4*expected b c < 7*b) →
      ComplexWitness b c (expected b c)
  /-- Pinned dense-right theorem, not a free normal-entry assumption. -/
  dense : ∀ b T q p : ℕ, NarrowChart b T q p →
    DenseRight T p → Witness b T q p
  /-- Left floor zero and right floor at least one. -/
  unequal : ∀ b T q p : ℕ, NarrowChart b T q p →
    UnequalFloor T p → Witness b T q p
  /-- Pinned aligned positive-remainder theorem. -/
  aligned : ∀ b T q p : ℕ, NarrowChart b T q p →
    Aligned T p → Witness b T q p
  /-- Canonical paper §§1–5: the actual nonbalanced secondary pencil,
      joint pole prescription, Hall–Rado and finite lifts. -/
  unbalanced : ∀ b T q p : ℕ, NarrowChart b T q p →
    Unbalanced T p → Witness b T q p

theorem local_of_paper_gates (g : PaperGates) {b T q p : ℕ}
    (h : NarrowChart b T q p) : Witness b T q p := by
  rcases classify h with hd | hu | ha | hb
  · exact g.dense b T q p h hd
  · exact g.unequal b T q p h hu
  · exact g.aligned b T q p h ha
  · exact g.unbalanced b T q p h hb

/-- Paper §6: exact arithmetic split plus actual supported gluing,
then the original finite integer-grid witness. Only the named
geometric gates remain to be discharged from the paper. -/
theorem complex_of_paper_gates (g : PaperGates)
    (b c : ℕ) (hb : 5 ≤ b) (hbc : b < c) (hc : c < 2*(b-1)) :
    ComplexWitness b c (expected b c) := by
  by_cases h : 26*b < 15*expected b c ∧ 4*expected b c < 7*b
  · obtain ⟨T₁,T₂,p₁,p₂,hT,hp,_,_,_,_,_,_,h₁,h₂⟩ :=
      NarrowStrip.split b c hb hbc hc h.1 h.2
    have l := local_of_paper_gates g h₁
    have r := local_of_paper_gates g h₂
    rw [← hp] at l r
    have H := SupportedGluing.two_blocks l r
    rw [hT,hp] at H
    exact H
  · exact g.outside b c hb hbc hc h

theorem exact_of_paper_gates (g : PaperGates) : H2Exact :=
  exact_of_complex (complex_of_paper_gates g)

#print axioms local_of_paper_gates
#print axioms complex_of_paper_gates
#print axioms exact_of_paper_gates
end ResearchVerification.Friedland.RectH2.PaperAssembly
