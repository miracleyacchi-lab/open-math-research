import MatchingPrimalAssembly

namespace RectangularH3.Boundary.Matching
open MvPolynomial
noncomputable section

variable {a b c r t q n : ℕ}

theorem donorEval_raw (E : CoupledLayout c q) (Q : Fin c × Fin t ↪ Fin r)
    (p : PairVar a b r → ℂ) (g : Fin c) (u : Fin t)
    (v : AssemblyDonorCol q t → ℂ) (j : Fin q) (i : Fin a) :
    donorEval E Q p g u v (j,i) =
      (∑ l, leftRaw p (Q (g,l)) i * v (.inl l)) +
      (∑ l, leftRaw p (Q (E.edge j g,l)) i * v (.inr (j,.inl l)) +
        leftRaw p (Q (g,u)) i * v (.inr (j,.inr ()))) := by
  let A := multiDonorBlock E Q g
  change ((assemblyDonorMatrix A u).map (eval p)).mulVec v (j,i) = _
  have h0 (l : Fin t) : ((assemblyDonorMatrix A u).map (eval p)) (j,i) (.inl l) =
      leftRaw p (Q (g,l)) i := by
    change eval p (X (Q (g,l), .inl i)) = _
    exact eval_X _
  have h1 (k : Fin q) (l : Fin t) :
      ((assemblyDonorMatrix A u).map (eval p)) (j,i) (.inr (k,.inl l)) =
        if j=k then leftRaw p (Q (E.edge k g,l)) i else 0 := by
    change eval p (if j=k then X (Q (E.edge k g,l), .inl i) else 0) = _
    by_cases h : j=k <;> simp [h,leftRaw]
  have h2 (k : Fin q) (s : Unit) :
      ((assemblyDonorMatrix A u).map (eval p)) (j,i) (.inr (k,.inr s)) =
        if j=k then leftRaw p (Q (g,u)) i else 0 := by
    change eval p (if j=k then X (Q (g,u), .inl i) else 0) = _
    by_cases h : j=k <;> simp [h,leftRaw]
  rw [Matrix.mulVec_apply_eq_sum,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [h0,h1,h2,Fintype.sum_sum_type]
  congr 1
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

/-- Exact raw row of the lower block: only the common donor, the receiver's
own private owner directions and the single distinguished radial vector.
No unequal label group, basis or quotient changes this equation. -/
theorem lower_raw (E : CoupledLayout c q) (Q : Fin c × Fin t ↪ Fin r)
    (p : PairVar a b r → ℂ) (e : Fin n ↪ Fin q) (m : Fin q) (g : Fin c)
    (v : PrimalCol a b r t q n → ℂ) (u : Fin t) (j : Fin n) (i : Fin a) :
    let G := (E.edge m).symm g
    ((primalMatrix E Q e m g).map (eval p)).mulVec v (.inr (u,j,i)) =
      (∑ l, leftRaw p (Q (G,l)) i * v (.inr (u,.inl l))) +
      (∑ l, leftRaw p (Q (E.edge (e j) G,l)) i * v (.inr (u,.inr (e j,.inl l))) +
        leftRaw p (Q (G,u)) i * v (.inr (u,.inr (e j,.inr ())))) := by
  dsimp only
  rw [slot_lower,donorEval_raw]

#print axioms lower_raw
end
end RectangularH3.Boundary.Matching
