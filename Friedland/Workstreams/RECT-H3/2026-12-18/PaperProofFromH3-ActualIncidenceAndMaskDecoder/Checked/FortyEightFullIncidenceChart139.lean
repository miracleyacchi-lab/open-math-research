import FortyEightFullLimit
import FortyEightRowMinor

/-! The literal target of a rational witness chart for the genuine
unreduced incidence. This uses the same simultaneous quotient,
radials, and outside list, not three separate rank tests. -/
namespace RectangularH3.FortyEight
open Module Matrix Set
noncomputable section
variable {a b r N ρ d : ℕ}

def rankRows139 (t : Fin d ↪ Fin b × Fin a)
    (Y : Fin b × Fin a → Fin d → ℂ)
    (x : Fin N → Fin a → ℂ) (A : Matrix (Fin N) (Fin ρ) ℂ) :
    Matrix (Fin ρ × Fin b × Fin a) (Fin b × Fin N) ℂ :=
  Matrix.of (fun k u => chartRow (tensorChart t Y) x A u k)

theorem fullIncidence_of_chart139
    (hρ : 0 < ρ) (hN : ρ ≤ N) {budget : ℝ}
    (t : Fin d ↪ Fin b × Fin a) (Y : Fin b × Fin a → Fin d → ℂ)
    (A : Matrix (Fin N) (Fin ρ) ℂ) (w : Fin r → Fin b → Fin a → ℂ)
    (x : Fin N → Fin a → ℂ)
    (hY : (Matrix.of Y).submatrix t id = 1)
    (hw : ∀ u k, tensorChart t Y (w u) k = 0)
    (hfull : ∀ u, minorDet A u ≠ 0)
    (hrank : ∀ m : ℕ, budget < m →
      ∀ (i : Fin m ↪ Fin ρ × Fin b × Fin a) (j : Fin m ↪ Fin b × Fin N),
        ((rankRows139 t Y x A).submatrix i j).det = 0) :
    FullIncidence d ρ budget w x := by
  let Q := tensorChart t Y
  refine ⟨hρ,hN,LinearMap.ker Q,A,tensor_chart_dimension t Y hY,
    fun u => LinearMap.mem_ker.mpr (funext (hw u)),hfull,?_⟩
  change (finrank ℂ (incidence (LinearMap.ker Q) x A) : ℝ) ≤ budget
  rw [incidence_chart_rank]
  by_contra! hn
  let m := finrank ℂ (Submodule.span ℂ (range (chartRow Q x A)))
  obtain ⟨i,j,hij⟩ := (minor_rank_iff (rankRows139 t Y x A) (d := m)).mp le_rfl
  exact hij (hrank m hn i j)

theorem generic_fullIncidence_chart139 {σ : Type*}
    (hρ : 0 < ρ) (hN : ρ ≤ N) {budget : ℝ}
    (t : Fin d ↪ Fin b × Fin a)
    (Y : (σ → ℂ) → Fin b × Fin a → Fin d → ℂ)
    (A : (σ → ℂ) → Matrix (Fin N) (Fin ρ) ℂ)
    (w : (σ → ℂ) → Fin r → Fin b → Fin a → ℂ)
    (x : (σ → ℂ) → Fin N → Fin a → ℂ)
    (hchart : Contact.Generic (fun z =>
      (Matrix.of (Y z)).submatrix t id = 1 ∧
      (∀ u k, tensorChart t (Y z) (w z u) k = 0) ∧
      (∀ u, minorDet (A z) u ≠ 0) ∧
      (∀ m : ℕ, budget < m →
        ∀ (i : Fin m ↪ Fin ρ × Fin b × Fin a) (j : Fin m ↪ Fin b × Fin N),
          ((rankRows139 t (Y z) (x z) (A z)).submatrix i j).det = 0))) :
    Contact.Generic (fun z => FullIncidence d ρ budget (w z) (x z)) :=
  hchart.mono (fun z ⟨hY,hw,hfull,hr⟩ =>
    fullIncidence_of_chart139 hρ hN t (Y z) (A z) (w z) (x z) hY hw hfull hr)

#print axioms generic_fullIncidence_chart139
end
end RectangularH3.FortyEight
