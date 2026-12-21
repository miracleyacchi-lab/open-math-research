import D8GalePairPack1422
import D8GalePairBasis1422
import D8GaleFactored1422
import BandNormalizedKernelBridge1200

namespace RectangularH3.Case3aD8Gale
open Gale Matrix
open scoped BigOperators
set_option maxRecDepth 8000
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩

def actualPair1422 : Matrix (Fin 437) (Fin (13*38)) (ZMod 1009) :=
  fun t k => (PN t k : ZMod 1009)

theorem actual_pair_reconstruction1422
    (L : Matrix (Fin 437) (Fin 437) (ZMod 1009))
    (hnorm : ∀ p (j : Fin 437 ⊕ Fin 57),
      (L * actualPair1422) p ((@finSumFinEquiv 437 57) j) =
      j.elim (fun q => (1 : Matrix (Fin 437) (Fin 437) (ZMod 1009)) p q)
        (fun f => -Ntop1422 p f)) :
    ∀ V, pairZero1422 x y V → ∃ z, ∀ j i, V j i = Matrix.mulVec N1422 z (j,i) := by
  intro V hV
  let v (k : Fin (13*38)) := V (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm k).1
  have hv : actualPair1422.mulVec v = 0 := by
    funext t
    simp only [actualPair1422, Matrix.mulVec, dotProduct, Pi.zero_apply]
    rw [← finProdFinEquiv.sum_comp,Fintype.sum_prod_type,Finset.sum_comm]
    simpa only [v, Equiv.symm_apply_apply, PN_read1422, Finset.mul_sum, mul_left_comm, mul_assoc]
      using hV t
  have hf : Matrix.submatrix flatN1422 (fun f : Fin 57 => (@finSumFinEquiv 437 57) (.inr f)) id = 1 := by
    ext a b
    change flatN1422 ((@finSumFinEquiv 437 57) (.inr a)) b = (1 : Matrix (Fin 57) (Fin 57) _) a b
    simp only [flatN1422, Equiv.symm_apply_apply, Sum.elim_inr, Matrix.one_apply]
  have hn (p : Fin 437) (j : Fin 437 ⊕ Fin 57) :
      (L * actualPair1422) p ((@finSumFinEquiv 437 57) j) = j.elim
        (fun q => (1 : Matrix (Fin 437) (Fin 437) (ZMod 1009)) p q)
        (fun q => -flatN1422 ((@finSumFinEquiv 437 57) (.inl p)) q) := by
    simpa only [flatN1422, Equiv.symm_apply_apply, Sum.elim_inl] using hnorm p j
  have he := RectangularH3.LowDeficit.BAND.kernel_reconstruct_of_normalized_table1200
    actualPair1422 flatN1422 L (@finSumFinEquiv 437 57) hf hn v hv
  let z (f : Fin 57) := v ((@finSumFinEquiv 437 57) (.inr f))
  refine ⟨z,fun j i => ?_⟩
  have hh := congrFun he (finProdFinEquiv (i,j))
  change Matrix.mulVec flatN1422 z (finProdFinEquiv (i,j)) = _ at hh
  simpa only [v, Equiv.symm_apply_apply, Matrix.mulVec, dotProduct, N1422] using hh.symm

#print axioms actual_pair_reconstruction1422
end RectangularH3.Case3aD8Gale
