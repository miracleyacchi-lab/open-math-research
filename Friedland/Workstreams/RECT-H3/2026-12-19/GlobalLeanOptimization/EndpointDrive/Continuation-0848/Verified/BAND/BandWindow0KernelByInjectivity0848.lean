import BandWindow0VerifiedPivot0848

namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped Matrix BigOperators

section
variable {K I C F P : Type*} [Field K] [Fintype C]
  [Fintype F] [Fintype P] [DecidableEq F]

/-- Completeness check for a recorded nullspace. The stored free-coordinate
rows must give identity, the basis columns must lie in the actual kernel,
and an isolating left multiplier must separate every pivot coordinate.
The result determines the unique reconstruction of a literal covector. -/
private theorem exact_of_free_and_injective_pivot
    (A : Matrix I C K) (N : Matrix C F K)
    (e : P ⊕ F ≃ C)
    (hN : A * N = 0)
    (hfree : N.submatrix (fun f => e (.inr f)) id = 1)
    (hpiv : Function.Injective (A.submatrix id (fun p => e (.inl p))).mulVec)
    (x : C → K) (hx : A.mulVec x = 0) :
    N.mulVec (fun f => x (e (.inr f))) = x := by
  let f : F → K := fun j => x (e (.inr j))
  let z := x - N.mulVec f
  have hzfree (j : F) : z (e (.inr j)) = 0 := by
    have h := congrFun (congrArg (fun M : Matrix F F K => M.mulVec f) hfree) j
    change (N.mulVec f) (e (.inr j)) = (1 : Matrix F F K).mulVec f j at h
    rw [Matrix.one_mulVec] at h
    change x (e (.inr j)) - N.mulVec f (e (.inr j)) = 0
    exact sub_eq_zero.mpr h.symm
  have hNz : A.mulVec (N.mulVec f) = 0 := by
    rw [Matrix.mulVec_mulVec, hN, Matrix.zero_mulVec]
  have hz : A.mulVec z = 0 := by
    rw [show z = x - N.mulVec f from rfl, Matrix.mulVec_sub, hx, hNz, sub_zero]
  have hp : (A.submatrix id (fun j : P => e (.inl j))).mulVec
      (fun j => z (e (.inl j))) = 0 := by
    funext i
    have hsum : (A.mulVec z) i =
        ((A.submatrix id (fun j : P => e (.inl j))).mulVec
          (fun j => z (e (.inl j)))) i := by
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
      rw [← e.sum_comp, Fintype.sum_sum_type]
      simp [hzfree]
    rw [← hsum,hz]
  have hzero : (fun j : P => z (e (.inl j))) = 0 :=
    hpiv (hp.trans (Matrix.mulVec_zero _).symm)
  have hzp (p : P) : z (e (.inl p)) = 0 := congrFun hzero p
  funext k
  obtain ⟨s,rfl⟩ := e.surjective k
  cases s with
  | inl p => exact (sub_eq_zero.mp (hzp p)).symm
  | inr q => exact (sub_eq_zero.mp (hzfree q)).symm

end

local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

/-- Exact archived Window0 kernel by injectivity, avoiding a matrix inverse. -/
theorem win0_kernel_injective_0848 (v : Fin 30 → ZMod 1009) (hv : win0A.mulVec v = 0) :
    win0N.mulVec (fun f => v (win0Split (.inr f))) = v :=
  exact_of_free_and_injective_pivot win0A win0N win0Split win0_AN_literal
    win0_free_literal win0_pivot_injective_0848 v hv

#print axioms win0_kernel_injective_0848
end RectangularH3.LowDeficit.BAND
