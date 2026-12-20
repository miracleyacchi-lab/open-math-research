import FiveCoreArbitraryBlocks
import Mathlib.Data.Matrix.Block

namespace RectangularH3.FiveCorePoles
open Matrix MvPolynomial
open scoped BigOperators

theorem assembled_cotangent_at_block {G : Type*} [Fintype G] [DecidableEq G]
    {I J : G → Type*} [∀ s, Fintype (J s)]
    (E : ∀ s, Matrix (I s) (J s) ℂ) (v : (Σ s, J s) → ℂ) (s : G) (r : I s) :
    (blockDiagonal' E).mulVec v ⟨s,r⟩ = (E s).mulVec (fun j => v ⟨s,j⟩) r := by
  rw [Matrix.mulVec_apply_eq_sum, ← Finset.univ_sigma_univ, Finset.sum_sigma, Matrix.mulVec_apply_eq_sum]
  rw [Finset.sum_eq_single s]
  · simp only [Matrix.blockDiagonal'_apply_eq]
  · intro t _ ht
    apply Finset.sum_eq_zero
    intro j _
    rw [Matrix.blockDiagonal'_apply_ne _ _ _ ht.symm,zero_mul]
  · simp

/-- All four coefficient families for each ordered pair may be assembled
as one finite block-diagonal annihilator matrix, with a single common
specialization of the original variables for every number of blocks. -/
theorem shared_block_matrix_zero
    {σ G : Type*} [Fintype G] [DecidableEq G] {I J : G → G → Type*}
    [∀ s t, Fintype (I s t)] [∀ s t, Fintype (J s t)]
    (E : ∀ s t, Matrix (I s t) (J s t) (MvPolynomial σ ℂ))
    (h : ∀ s t, ∃ z : σ → ℂ, Function.Surjective ((E s t).transpose.map (eval z)).mulVec) :
    ∃ z : σ → ℂ,
      ∀ v : (Σ p : G × G, J p.1 p.2) → ℂ,
        ((blockDiagonal' (fun p : G × G => E p.1 p.2)).map (eval z)).mulVec v = 0 → v = 0 := by
  obtain ⟨z,hz⟩ := shared_block_cotangent_zero E h
  refine ⟨z,?_⟩
  intro v hv
  rw [blockDiagonal'_map _ _ (map_zero _)] at hv
  have hb : ∀ s t,
      ((E s t).map (eval z)).mulVec (fun j => v ⟨(s,t),j⟩) = 0 := by
    intro s t
    funext i
    have he := congrFun hv ⟨(s,t),i⟩
    exact (assembled_cotangent_at_block (I := fun p : G × G => I p.1 p.2)
      (J := fun p : G × G => J p.1 p.2) (fun p => (E p.1 p.2).map (eval z)) v (s,t) i).symm.trans he
  have hw := hz _ hb
  funext p
  obtain ⟨⟨s,t⟩,j⟩ := p
  exact congrFun (congrFun (congrFun hw s) t) j

#print axioms shared_block_matrix_zero
end RectangularH3.FiveCorePoles
