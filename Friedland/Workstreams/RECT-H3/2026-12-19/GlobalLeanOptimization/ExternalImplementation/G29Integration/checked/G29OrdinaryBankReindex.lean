import G29TwoBankReadback

namespace RectangularH3.External.G29
open scoped BigOperators Matrix
variable {K Q J : Type*} [Field K] [Fintype Q] {m n : Nat}

/-- Reindex an actual transpose bank only once. No assumptions about
literal data, the row-reduction algorithm or the chosen field are used. -/
def flatBank01 (A : Matrix (Fin 2 × Q) J K) (k : Fin 2)
    (sel : Fin m → J) (coord : Q ≃ Fin (n+1)) : Matrix (Fin m) (Fin (n+1)) K :=
  Matrix.of fun i j => A (k,coord.symm j) (sel i)

theorem transpose_bank_kernel_of_flat01
    (A : Matrix (Fin 2 × Q) J K) (k : Fin 2) (sel : Fin m → J)
    (coord : Q ≃ Fin (n+1)) (q : Q → K)
    (hflat : ∀ u, (flatBank01 A k sel coord).mulVec u = 0 →
      ∃ t : K, u = t • (q ∘ coord.symm))
    (v : Q → K)
    (hv : ∀ i, transposeRestricted01 A k (sel i) v = 0) :
    ∃ t : K, v = t • q := by
  let u := v ∘ coord.symm
  have hu : (flatBank01 A k sel coord).mulVec u = 0 := by
    funext i
    rw [Matrix.mulVec_apply_eq_sum]
    change (∑ j : Fin (n+1), A (k,coord.symm j) (sel i) * v (coord.symm j)) = 0
    exact (coord.symm.sum_comp (fun z => A (k,z) (sel i) * v z)).trans (hv i)
  obtain ⟨t, ht⟩ := hflat u hu
  refine ⟨t,?_⟩
  funext z
  have hz := congrFun ht (coord z)
  simpa only [u, Function.comp_apply, Equiv.symm_apply_apply, Pi.smul_apply] using hz

#print axioms transpose_bank_kernel_of_flat01
end RectangularH3.External.G29
