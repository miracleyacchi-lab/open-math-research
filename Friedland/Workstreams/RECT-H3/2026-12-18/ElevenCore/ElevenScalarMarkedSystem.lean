import ElevenNonmarkedIndex

namespace RectangularH3.ElevenCore

abbrev ScalarDomain := Fin 9 × Fin 6 → ℂ
abbrev ScalarTarget := Fin 13 → ℂ
abbrev ScalarSystem := ScalarDomain →ₗ[ℂ] ScalarTarget
abbrev ScalarVariations := Fin 35 → (Fin 9 → ℂ) × (Fin 6 → ℂ)

def fixedMarkSystems (z : Fin 13 → ℂ) : Submodule ℂ ScalarSystem where
  carrier := {F | ∀ j, F (scalarBasisFamily z (scalarMarkIndex j)) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro F G hF hG j
    change F (scalarBasisFamily z (scalarMarkIndex j)) +
      G (scalarBasisFamily z (scalarMarkIndex j)) = 0
    rw [hF j,hG j,add_zero]
  smul_mem' := by
    intro c F hF j
    change c • F (scalarBasisFamily z (scalarMarkIndex j)) = 0
    rw [hF j,smul_zero]

theorem scalarEvaluation_mem_fixed (z : Fin 13 → ℂ)
    (hz : Function.Injective z) :
    scalarEvaluation z ∈ fixedMarkSystems z := by
  intro j
  have h : scalarBasisFamily z (scalarMarkIndex j) ∈
      Submodule.span ℂ (Set.range (scalarBasisFamily z)) :=
    Submodule.subset_span ⟨scalarMarkIndex j,rfl⟩
  rw [scalarBasisFamily_span z hz] at h
  exact h

noncomputable def scalarBaseFactors (z : Fin 13 → ℂ) : ScalarVariations :=
  fun j => scalarFactors z (nonmarkedPick j)

def scalarIncidence (z : Fin 13 → ℂ)
    (d : ScalarVariations) (P : fixedMarkSystems z) :
    Fin 35 → ScalarTarget :=
  fun j => (scalarEvaluation z + P.val)
    (scalarProduct (d j).1 (d j).2)

theorem scalarIncidence_base (z : Fin 13 → ℂ) (hz : Function.Injective z) :
    scalarIncidence z (scalarBaseFactors z) 0 = 0 := by
  funext j
  change scalarEvaluation z
    (scalarProduct (scalarFactors z (nonmarkedPick j)).1
      (scalarFactors z (nonmarkedPick j)).2) = 0
  rw [scalarFactors_product]
  have h := Submodule.subset_span (R := ℂ)
    (s := Set.range (scalarBasisFamily z)) (Set.mem_range_self (nonmarkedPick j))
  rw [scalarBasisFamily_span z hz] at h
  exact h

theorem scalarIncidence_fixed_marks (z : Fin 13 → ℂ)
    (hz : Function.Injective z) (P : fixedMarkSystems z) (j : Unit ⊕ Fin 5) :
    (scalarEvaluation z + P.val) (scalarBasisFamily z (scalarMarkIndex j)) = 0 := by
  change scalarEvaluation z (scalarBasisFamily z (scalarMarkIndex j)) +
    P.val (scalarBasisFamily z (scalarMarkIndex j)) = 0
  rw [scalarEvaluation_mem_fixed z hz j, P.property j, add_zero]

end RectangularH3.ElevenCore
