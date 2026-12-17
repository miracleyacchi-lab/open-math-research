import WideOldRank82
import WideRankCap86

/-! Generic capacity of the actual old polynomial columns is sufficient for
a physical schedule. There is no sharpness requirement on the stated bound. -/
namespace RectangularH3.FortyEight.Wide67
open Matrix Module MvPolynomial
noncomputable section
variable {a b r : ℕ} {I σ η : Type} [Fintype I]

def oldMatrix92 (A : PairPolys a b I σ) :
    Matrix (Fin b × Fin a) I (MvPolynomial σ ℂ) :=
  Matrix.of fun p i => A i p.1 p.2

theorem old_matrix_rank92 (A : PairPolys a b I σ) (z : σ → ℂ) :
    Gale.rankC ((oldMatrix92 A).map (eval z)) = finrank ℂ (oldSpace A z) := by
  have he : ((oldMatrix92 A).map (eval z)).col = pairFlat a b ∘ oldColumns A z := rfl
  unfold Gale.rankC
  rw [Matrix.range_mulVecLin,he]
  change finrank ℂ (Submodule.span ℂ (Set.range
    ((pairFlat a b).toLinearMap ∘ oldColumns A z))) = _
  rw [Set.range_comp, ← Submodule.map_span,LinearEquiv.finrank_map_eq]
  rfl

theorem uniform_old_capacity92 (A : PairPolys a b I σ) (n : ℕ)
    (h : Contact.Generic (fun z => finrank ℂ (oldSpace A z) + n ≤ a*b))
    (z : σ → ℂ) : finrank ℂ (oldSpace A z) + n ≤ a*b := by
  obtain ⟨v,hv⟩ := h.nonempty
  have hn : n ≤ a*b := by omega
  have hg : Contact.Generic (fun x =>
      Gale.rankC ((oldMatrix92 A).map (eval x)) ≤ a*b - n) := by
    apply h.mono
    intro x hx
    rw [old_matrix_rank92]
    omega
  have hz := uniform_old_rank82 (oldMatrix92 A) (a*b-n) hg z
  rw [old_matrix_rank92] at hz
  omega

/-- Slot labels are the elements of the actual set difference, not a
made-up set of independent variables. -/
def genericFixedSchedule92 (C O : Finset (Fin r))
    (A : PairPolys a b I (PriorCoordinates a b O η))
    (h : Contact.Generic (fun z => finrank ℂ (oldSpace A z) + (C \ O).card ≤ a*b)) :
    ActualSchedule a b r η :=
  attainedFixedSchedule86 C O A (uniform_old_capacity92 A _ h)

theorem generic_actualLabel92 (C O : Finset (Fin r))
    (A : PairPolys a b I (PriorCoordinates a b O η))
    (h : Contact.Generic (fun z => finrank ℂ (oldSpace A z) + (C \ O).card ≤ a*b))
    (j : Fin (C \ O).card) :
    (genericFixedSchedule92 C O A h).labels j ∈ C ∧
      (genericFixedSchedule92 C O A h).labels j ∉ O :=
  actualLabel86 C O A (uniform_old_capacity92 A _ h) j

#print axioms old_matrix_rank92
#print axioms uniform_old_capacity92
#print axioms generic_actualLabel92
end
end RectangularH3.FortyEight.Wide67
