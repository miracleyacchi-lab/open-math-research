import SharedPairG59
import AugLowG59
namespace RectangularH3.G59
noncomputable section
open scoped BigOperators
variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

omit [Fintype I] in
/-- A checked pair block provides a donor relation whose crossed vector
is provably outside the recipient derivative span. This is the exact
residual that must survive the physical eta shift. -/
theorem pair_residue (H : Matrix I J ℂ) (R : Matrix K L ℂ) (C : Matrix K J ℂ)
    (h : Function.Surjective (Matrix.fromBlocks H (0 : Matrix I L ℂ) C R).mulVec)
    (hm : Fintype.card K = Fintype.card L+1) :
    ∃ u : J → ℂ, H.mulVec u = 0 ∧ C.mulVec u ∉ LinearMap.range R.mulVecLin := by
  classical
  have hn : LinearMap.range R.mulVecLin ≠ ⊤ := by
    intro he
    have hk := LinearMap.finrank_range_add_finrank_ker R.mulVecLin
    rw [he,finrank_top] at hk
    simp only [Module.finrank_fintype_fun_eq_card] at hk
    omega
  obtain ⟨y,hy⟩ : ∃ y : K → ℂ, y ∉ LinearMap.range R.mulVecLin := by
    by_contra! hh
    exact hn (top_unique (fun x _ => hh x))
  obtain ⟨q,hq⟩ := h (Sum.elim (fun _ => 0) y)
  rw [Matrix.fromBlocks_mulVec] at hq
  refine ⟨q ∘ Sum.inl,?_,?_⟩
  · funext i
    simpa using congrFun hq (.inl i)
  · intro hc
    have hw := (LinearMap.range R.mulVecLin).add_mem hc ⟨q ∘ Sum.inr,rfl⟩
    have he : C.mulVec (q ∘ Sum.inl) + R.mulVec (q ∘ Sum.inr) = y := by
      funext k
      exact congrFun hq (.inr k)
    exact hy (he ▸ hw)

#print axioms pair_residue
end
end RectangularH3.G59
