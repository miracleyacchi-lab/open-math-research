import ActualConormalTests144
import FortyEightRowMinor

namespace RectangularH3.FortyEight.Mixed
open Matrix Module MvPolynomial Submodule
noncomputable section
variable {a b c : ℕ}

/-- Given separate maximal-Jacobian incidence witnesses for numerical
matrix ranks, retain all the ranks with the same moving conormal. -/
theorem invariantConormalRankTests144 (h : Strict a b c)
    (hfail : ¬ GridSpan a b c (expected a b c))
    (n : ℕ) (I J : Fin n → Type*) [∀ k, Fintype (I k)] [∀ k, Fintype (J k)]
    (A : ∀ k, Matrix (I k) (J k)
      (MvPolynomial (Marks (expected a b c) a b c ⊕ TensorIndex a b c) ℂ))
    (d : Fin n → ℕ)
    (hA : ∀ k, ∃ (z : Marks (expected a b c) a b c → ℂ) (v : TensorIndex a b c → ℂ),
      (∀ x, Gale.rankC ((rawJac (expected a b c) a b c).map (eval x)) ≤
        Gale.rankC ((rawJac (expected a b c) a b c).map (eval z))) ∧ IsConormal133 z v ∧
        d k ≤ ((A k).map (eval (Sum.elim z v))).rank) :
    ∃ T : ConormalWord133 (expected a b c) a b c,
      (∀ z g, eval (z ∘ markAction a b c g) ∘ T = eval z ∘ T) ∧
      (∀ z, IsConormal133 z (eval z ∘ T)) ∧
      Contact.Generic (fun z => eval z ∘ T ≠ 0 ∧
        ∀ k, d k ≤ ((A k).map (eval (Sum.elim z (eval z ∘ T)))).rank) := by
  classical
  choose z v hmax hv hd using hA
  have hr (k : Fin n) : ∃ (p : Fin (d k) ↪ I k) (q : Fin (d k) ↪ J k),
      ((((A k).map (eval (Sum.elim (z k) (v k)))).submatrix p q)).det ≠ 0 := by
    apply (minor_rank_iff _).mp
    simpa only [Matrix.rank_eq_finrank_span_cols] using hd k
  choose p q hpq using hr
  let f (k : Fin n) := ((A k).submatrix (p k) (q k)).det
  have ev (z : Marks (expected a b c) a b c → ℂ) (v : TensorIndex a b c → ℂ)
      (k : Fin n) : eval (Sum.elim z v) (f k) =
        (((A k).map (eval (Sum.elim z v))).submatrix (p k) (q k)).det := by
    exact RingHom.map_det (eval (Sum.elim z v)) ((A k).submatrix (p k) (q k))
  obtain ⟨T,hTs,hTc,ht⟩ := invariantConormalTests144 h hfail n f
    (fun k => ⟨z k,v k,hmax k,hv k,by rw [ev]; exact hpq k⟩)
  refine ⟨T,hTs,hTc,ht.mono ?_⟩
  rintro x ⟨hn,hf⟩
  refine ⟨hn,fun k => ?_⟩
  have hh := (minor_rank_iff ((A k).map (eval (Sum.elim x (eval x ∘ T))))).mpr
    ⟨p k,q k,by rw [← ev]; exact hf k⟩
  simpa only [Matrix.rank_eq_finrank_span_cols] using hh

#print axioms invariantConormalRankTests144
end
end RectangularH3.FortyEight.Mixed
