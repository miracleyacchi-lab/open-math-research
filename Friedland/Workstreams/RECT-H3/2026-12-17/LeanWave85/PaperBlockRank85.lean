import PaperAffineGaleJet84
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Matrix.Block

namespace RectangularH3.Paper
open Matrix Module
open scoped Matrix
variable {K P F R : Type} [Field K] [Fintype P] [Fintype F] [Fintype R]

omit [Fintype R] in
theorem blockMap_rank85 (A : Matrix P P K) (B : Matrix P F K)
    (C : Matrix R P K) (D : Matrix R F K) :
    (fromBlocks A B C D).rank = finrank K (LinearMap.range (blockMap83 A B C D)) := by
  let U := LinearEquiv.sumArrowLequivProdArrow P F K K
  let V := LinearEquiv.sumArrowLequivProdArrow P R K K
  let M := fromBlocks A B C D
  have hm : M.mulVecLin = V.symm.toLinearMap.comp ((blockMap83 A B C D).comp U.toLinearMap) := by
    apply LinearMap.ext
    intro x
    change M *ᵥ x = _
    rw [show M = fromBlocks A B C D from rfl, fromBlocks_mulVec]
    rfl
  change finrank K (LinearMap.range M.mulVecLin) = _
  rw [hm,LinearMap.range_comp,
    LinearMap.range_comp_of_range_eq_top _ U.range,LinearEquiv.finrank_map_eq]

omit [Fintype R] in
theorem block_rank_bound85 (M N : Matrix (P ⊕ R) (P ⊕ F) K) (t : K)
    (hm : (M+t•N).rank ≤ Fintype.card P) :
    finrank K (LinearMap.range (blockMap83 (M.toBlocks₁₁+t•N.toBlocks₁₁)
      (M.toBlocks₁₂+t•N.toBlocks₁₂) (M.toBlocks₂₁+t•N.toBlocks₂₁)
      (M.toBlocks₂₂+t•N.toBlocks₂₂))) ≤ Fintype.card P := by
  have he : fromBlocks (M.toBlocks₁₁+t•N.toBlocks₁₁)
      (M.toBlocks₁₂+t•N.toBlocks₁₂) (M.toBlocks₂₁+t•N.toBlocks₂₁)
      (M.toBlocks₂₂+t•N.toBlocks₂₂) = M+t•N := by
    apply Matrix.ext
    intro i j
    cases i <;> cases j <;> rfl
  rwa [←blockMap_rank85,he]

#print axioms blockMap_rank85
#print axioms block_rank_bound85
end RectangularH3.Paper
