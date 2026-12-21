import ThirdW2FiniteRight0113

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
open scoped BigOperators
variable {K I P : Type*} [Field K] [Fintype I] [Fintype P] {m : ℕ}

/-- For a physical rank-ρ radical, choose rows and columns of one
actual nonzero ρ-minor. A chart retains all raw parameters, costs
exactly card I−ρ free coordinates, and covers the original radical
without assuming that every matrix row was independently chosen.
Coverage suffices for the bad-state dimension bound. -/
theorem g9_actual_radical_charts0245
    (d : MvPolynomial (Fin m) K) (A : Matrix P I (Localization.Away d)) (ρ : ℕ) :
    ∃ C : ((Fin ρ ↪ P) × (Fin ρ ↪ I)) → W2.KernelChart d I (Fintype.card I-ρ),
      ∀ (z : Fin m → K) (hz : eval z d ≠ 0) (x : I → K),
        let f := g7PathEval d z hz
        (A.map f).rank = ρ → (A.map f).mulVec x = 0 →
        ∃ q : (Fin ρ ↪ P) × (Fin ρ ↪ I), W2.ReadKernelChart d (C q) z hz x := by
  classical
  have hEx (q : (Fin ρ ↪ P) × (Fin ρ ↪ I)) :=
    W2.chart_for_one_right_label d (A.submatrix q.1 id) q.2
      (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_fin] using original_centre_free_slots q.2))
  choose C hC using hEx
  refine ⟨C,?_⟩
  intro z hz x
  dsimp only
  intro hR hK
  let f := g7PathEval d z hz
  let M := A.map f
  obtain ⟨r,c,hr,hc,hd⟩ := actual_rank_pivot_exists M
  let E : Fin ρ ≃ Fin M.rank := finCongr hR.symm
  let p : Fin ρ ↪ P := E.toEmbedding.trans ⟨r,hr⟩
  let q : Fin ρ ↪ I := E.toEmbedding.trans ⟨c,hc⟩
  have heq : (((A.submatrix p id).map f).submatrix id q) =
      (M.submatrix r c).submatrix E E := by
    ext i j
    rfl
  have hp : (((A.submatrix p id).map f).submatrix id q).det ≠ 0 := by
    rw [heq,Matrix.det_submatrix_equiv_self]
    exact hd
  have hx : ((A.submatrix p id).map f).mulVec x = 0 := by
    funext i
    exact congrFun hK (p i)
  exact ⟨(p,q), hC (p,q) z hz x hp hx⟩

#print axioms g9_actual_radical_charts0245
end RectangularH3.ThirdG9
