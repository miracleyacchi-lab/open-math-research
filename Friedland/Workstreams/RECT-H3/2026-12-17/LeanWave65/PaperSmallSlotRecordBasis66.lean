import PaperSmallSlotKernel66
import PaperSmallSlotDominance65
namespace RectangularH3.Paper.SmallSeam

theorem dominant_with_kernel_basis (p : MvPolynomial RecordIdx ℂ) (hp : p ≠ 0) :
    ∃ (r : RecordIdx → ℂ) (v : Moves),
      MvPolynomial.eval r p ≠ 0 ∧ SlotGood v ∧
      LinearIndependent ℂ (fun i : Fin 26 => (liveBasis v).row (Sum.inl i)) ∧
      LinearMap.ker (evalPsi (readRecord r)) =
        Submodule.span ℂ (Set.range (fun i : Fin 26 => (liveBasis v).row (Sum.inl i))) := by
  obtain ⟨r, ⟨v, hGood, hmark, hmove⟩, hpEval⟩ := scalar_records_dominate p hp
  exact ⟨r, v, hpEval, hGood, liveCore_independent v hGood.1,
    liveCore_spans_kernel (readRecord r) v hGood.1 hmark hmove⟩

#print axioms dominant_with_kernel_basis
end RectangularH3.Paper.SmallSeam
