import SixOneActualD1BankReadback
namespace RectangularH3.FirstAxes.SixOne
open Matrix Function
noncomputable section
theorem actualD1_subbank_onto_of_readback {k s : ℕ} (i : Fin 3) (side : Bool)
    {P Row : Type} [Fintype P]
    (M : Matrix Row (ActualD1Exterior k s (d1ActualPacketTarget (i,side)) ⊕ P) ℂ)
    (h : Surjective (M.submatrix id (actualD1ExteriorColumnEquiv k s i side P)).mulVec) :
    Surjective M.mulVec := by
  intro y
  obtain ⟨v,hv⟩ := h y
  refine ⟨v ∘ (actualD1ExteriorColumnEquiv k s i side P).symm,?_⟩
  simpa only [Matrix.submatrix_mulVec_equiv,Function.comp_id] using hv
end
end RectangularH3.FirstAxes.SixOne
