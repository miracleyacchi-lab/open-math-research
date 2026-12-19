import CoreFanFoldedProjectedColumns522

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial RectangularH3.Contact
noncomputable section

/-- A single correct-size independent selected projection gives the
generic full selected rank for its fixed labelled test. -/
theorem folded_projected_rank_open524 {a b c r : ℕ} {σ : Type*}
    (inc : Arm293 a b c r → σ) (f : Fiber293 a b c → MvPolynomial σ ℂ)
    (i : Fin r) (U : Finset (Fin r)) (x₀ : σ → ℂ)
    (h₀ : ((foldedProjectedColumn522 inc f i U).map (eval x₀)).rank = U.card) :
    Generic (fun x : σ → ℂ =>
      ((foldedProjectedColumn522 inc f i U).map (eval x)).rank = U.card) := by
  apply (fan_generic_poly_rank294 (foldedProjectedColumn522 inc f i U) x₀).mono
  intro x hx
  rw [h₀] at hx
  have hle : ((foldedProjectedColumn522 inc f i U).map (eval x)).rank ≤ U.card := by
    simpa using Matrix.rank_le_card_width
      ((foldedProjectedColumn522 inc f i U).map (eval x))
  exact hle.antisymm hx

theorem folded_projected_rank_iff524 {a b c r : ℕ} {σ : Type*}
    (inc : Arm293 a b c r → σ) (f : Fiber293 a b c → MvPolynomial σ ℂ)
    (x : σ → ℂ) (i : Fin r) (U : Finset (Fin r)) :
    let m := literalMarkOf294 (x ∘ inc)
    let T := slices293 (fun p => eval x (f p))
    ((foldedProjectedColumn522 inc f i U).map (eval x)).rank = U.card ↔
      LinearIndependent ℂ (fun j : U => (fixedPairMatrix364 m i).mulVecLin (T *ᵥ m.z j.val)) := by
  dsimp only
  let M := (foldedProjectedColumn522 inc f i U).map (eval x)
  have hcol : M.col = fun j : U => (fixedPairMatrix364 (literalMarkOf294 (x ∘ inc)) i).mulVecLin
    (slices293 (fun p => eval x (f p)) *ᵥ (literalMarkOf294 (x ∘ inc)).z j.val) := by
    funext j
    rw [show M.col j = _ from folded_projected_col_eval522 inc f x i U j]
    exact (Matrix.mulVec_mulVec _ _ _).symm
  rw [← hcol,linearIndependent_iff_card_eq_finrank_span,Set.finrank,← Matrix.rank_eq_finrank_span_cols]
  change M.rank = U.card ↔ Fintype.card U = M.rank
  rw [Fintype.card_coe]
  exact eq_comm

#print axioms folded_projected_rank_iff524
#print axioms folded_projected_rank_open524
end
end RectangularH3.FortyEight.SmallWide
