import SplitR2EmbedFrozen172
import SplitR2BankEmbed172
import SplitFrozenNestedVandermonde172

namespace RectangularH3.SmallWide.Split169
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split172
noncomputable section

abbrev R2FrozenReceiverFrame := Fin 39 ⊕ Fin 27 ≃ Fin 66
abbrev R2FrozenSuccessorFrame (j : Fin 12) :=
  let X := r2EmbeddingData j
  Fin X.s ⊕ Fin (66-X.s) ≃ Fin 66
abbrev R2FrozenDonorFrame (j : Fin 12) :=
  let X := r2EmbeddingData j
  Fin (66-X.s) ⊕ Fin 13 ≃ Fin X.m

def r2NestedLiteral (j : Fin 12) (S : R2FrozenSuccessorFrame j)
    (D : R2FrozenReceiverFrame) (E : R2FrozenDonorFrame j) :
    Matrix (Fin 27) (Fin 27) (MvPolynomial (RawVar 593 66) ℂ) :=
  let X := r2EmbeddingData j
  let h := r2_embedding_ok j
  frozenNestedMatrix (r2FrozenLabels X h) S D E (r2UnitsEmb X h)
    (r2SurvivesEmb X h) X.cutoff (r2ActualBankEquiv j)

theorem r2_nested_literal_local (j : Fin 12) (S : R2FrozenSuccessorFrame j)
    (D : R2FrozenReceiverFrame) (E : R2FrozenDonorFrame j)
    (hSD : ∀ u v, outPart S u≠outPart D v) :
    ∃ p : RawVar 593 66 → ℂ, (r2NestedLiteral j S D E).map (eval p)=1 := by
  let X := r2EmbeddingData j
  let h := r2_embedding_ok j
  obtain ⟨p, hp, _, _⟩ := frozen_nested_vandermonde_local
    (r2FrozenLabels X h) S D E (r2UnitsEmb X h) (r2SurvivesEmb X h) X.cutoff
    (r2ActualBankEquiv j) hSD h.m_eq h.cutoff_lo h.cutoff_hi (r2_units_cutoff X h)
  exact ⟨p,hp⟩

#print axioms r2_nested_literal_local
end
end RectangularH3.SmallWide.Split169
