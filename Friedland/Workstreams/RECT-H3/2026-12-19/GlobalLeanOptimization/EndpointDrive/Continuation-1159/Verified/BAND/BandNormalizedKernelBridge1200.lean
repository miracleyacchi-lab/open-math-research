import BandExactNullspaceRows

namespace RectangularH3.LowDeficit.BAND

open Matrix
open scoped BigOperators Matrix

variable {K I C F P : Type*} [Field K] [Fintype I] [Fintype C]
  [Fintype F] [Fintype P] [DecidableEq F] [DecidableEq P]

/-- A one-sided checker for the kernel consumers in the D8 transport.
A row combination is enough to contain the actual kernel: no false
identification of a recorded matrix with the physical matrix is used.
For equality of kernels one separately checks actual annihilation. -/
theorem kernel_reconstruct_of_normalized_rows1200
    (A : Matrix I C K) (N : Matrix C F K) (L : Matrix P I K)
    (e : P ⊕ F ≃ C)
    (hfree : N.submatrix (fun f => e (.inr f)) id = 1)
    (hpiv : (L * A).submatrix id (fun p => e (.inl p)) = 1)
    (hrel : (L * A) * N = 0)
    (x : C → K) (hx : A.mulVec x = 0) :
    N.mulVec (fun f => x (e (.inr f))) = x := by
  apply exact_of_free_and_pivot (L * A) N 1 e hrel hfree (by simpa only [Matrix.one_mul] using hpiv)
  rw [← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]

/-- One fused product check with a square pivot block. Unlike the reverse
product [I | -A_free], this product checks only the smaller normalized
target when row-elimination words are available. -/
theorem kernel_reconstruct_of_normalized_table1200
    (A : Matrix I C K) (N : Matrix C F K) (L : Matrix P I K)
    (e : P ⊕ F ≃ C)
    (hfree : N.submatrix (fun f => e (.inr f)) id = 1)
    (hnorm : ∀ p j, (L * A) p (e j) =
      j.elim (fun q => (1 : Matrix P P K) p q)
        (fun q => -N (e (.inl p)) q))
    (x : C → K) (hx : A.mulVec x = 0) :
    N.mulVec (fun f => x (e (.inr f))) = x := by
  apply kernel_reconstruct_of_normalized_rows1200 A N L e hfree
  · ext p q
    exact hnorm p (.inl q)
  · ext p q
    change (∑ i : C, (L * A) p i * N i q) = 0
    rw [← e.sum_comp, Fintype.sum_sum_type]
    simp only [hnorm, Sum.elim_inl, Sum.elim_inr]
    have hf (j : F) : N (e (.inr j)) q = (1 : Matrix F F K) j q :=
      congrFun (congrFun hfree j) q
    simp only [hf, Matrix.one_apply, ite_mul, mul_ite, one_mul, mul_one, zero_mul,
      mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      add_neg_cancel]
  · exact hx

#print axioms kernel_reconstruct_of_normalized_rows1200
#print axioms kernel_reconstruct_of_normalized_table1200
end RectangularH3.LowDeficit.BAND
