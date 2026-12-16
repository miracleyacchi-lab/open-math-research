import PacketReceiver
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Exact exterior completion

Injectivity on the occupied prefix suffices. Each remaining coordinate
requires just one *ordinary* exterior label.
-/
namespace RectangularH3.Packet.Star
open Matrix

noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]

theorem onto_dual (A : Matrix I J ℂ) (hi : Function.Injective A.mulVec) :
    Function.Surjective A.vecMul := by
  classical
  obtain ⟨g,hg⟩ := A.mulVecLin.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  refine Matrix.vecMul_surjective_iff_exists_left_inverse.mpr
    ⟨LinearMap.toMatrix' g,?_⟩
  apply Matrix.mulVec_injective
  funext x
  rw [← Matrix.mulVec_mulVec,LinearMap.toMatrix'_mulVec,Matrix.one_mulVec]
  exact LinearMap.congr_fun hg x

theorem extend_prefix {K N : ℕ} (h : N≤K) (A : Matrix I (Fin N) ℂ)
    (hi : Function.Injective A.mulVec) (S : Submodule ℂ (Fin K → ℂ))
    (R : I → Fin K → ℂ) (hr : ∀ i, R i ∈ S)
    (he : ∀ i (q : Fin N), R i (Fin.castLE h q) = A i q)
    (hext : ∀ q : Fin K, N≤q.val → axis q ∈ S) :
    S = ⊤ := by
  apply coefficient_cover S {p : Fin K | p.val < N}
  · intro v
    obtain ⟨u,hu⟩ := onto_dual A hi (fun q => v (Fin.castLE h q))
    refine ⟨∑ i, u i • R i,S.sum_mem fun i _ => S.smul_mem _ (hr i),?_⟩
    intro q hq
    let q' : Fin N := ⟨q.val,hq⟩
    have he' (i : I) : R i q = A i q' := he _ q'
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,he']
    exact congrFun hu q'
  · intro j hj
    exact hext j (le_of_not_gt hj)

end
#print axioms extend_prefix
end RectangularH3.Packet.Star
