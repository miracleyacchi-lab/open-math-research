import FortyEightMinorBalance
import FortyEightIncidence

/-! Row scaling does not increase the true incidence dimension. -/
namespace RectangularH3.FortyEight
open Module
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {b N ρ : ℕ}

theorem scaled_incidence_le (S : Submodule ℂ (Fin b → V)) (x : Fin N → V)
    (A : Matrix (Fin N) (Fin ρ) ℂ) (r : Fin N → ℂ) :
    incidence S x (scaleRows r A) ≤ incidence S x A := by
  apply Submodule.span_le.mpr
  rintro _ ⟨t,rfl⟩
  have h : (fun k => A t.2 k • S.mkQ (Pi.single t.1 (x t.2))) ∈ incidence S x A :=
    Submodule.subset_span ⟨t,rfl⟩
  have hh := (incidence S x A).smul_mem (r t.2) h
  have he : (fun k => scaleRows r A t.2 k • S.mkQ (Pi.single t.1 (x t.2))) =
      r t.2 • (fun k => A t.2 k • S.mkQ (Pi.single t.1 (x t.2))) := by
    funext k
    exact mul_smul _ _ _
  rw [← he] at hh
  exact hh

theorem balance_incidence (S : Submodule ℂ (Fin b → V)) (x : Fin N → V)
    (A : Matrix (Fin N) (Fin ρ) ℂ)
    (hr : 0 < ρ) (hn : ρ ≤ N) (h : ∀ t, minorDet A t ≠ 0) :
    ∃ r : Fin N → ℂ, (∀ i, r i ≠ 0) ∧ MaximalBases (scaleRows r A) ∧
      finrank ℂ (incidence S x (scaleRows r A)) ≤ finrank ℂ (incidence S x A) := by
  have : FiniteDimensional ℂ (incidence S x A) := incidence_finite S x A
  obtain ⟨r,hnz,hm⟩ := balance_maximal_bases A hr hn h
  exact ⟨r,hnz,hm,Submodule.finrank_mono (scaled_incidence_le S x A r)⟩

#print axioms scaled_incidence_le
#print axioms balance_incidence
end RectangularH3.FortyEight
