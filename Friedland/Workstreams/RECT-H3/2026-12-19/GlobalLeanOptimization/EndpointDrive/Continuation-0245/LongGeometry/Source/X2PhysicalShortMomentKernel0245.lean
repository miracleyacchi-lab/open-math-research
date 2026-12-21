import X2PhysicalSegmentWeights0245

/-! V24 §8.42, r<k. On any chosen r+2 actual node labels the
homogeneous moments through r have the last-coefficient dual vector.
Every one of its components is nonzero. This single vector serves
both colors of the original output. -/
namespace RectangularH3.X2
open Polynomial
open scoped BigOperators

noncomputable def shortMomentKernel0245 {K : Type*} [Field K] {n : ℕ}
    (α : Fin (n+1) → K) (i : Fin (n+1)) : K :=
  (Lagrange.basis Finset.univ α i).coeff n

theorem short_moment_kernel_ne_zero_0245 {K : Type*} [Field K] {n : ℕ}
    (α : Fin (n+1) → K) (hi : Function.Injective α) (i : Fin (n+1)) :
    shortMomentKernel0245 α i ≠ 0 := by
  unfold shortMomentKernel0245
  have hd := Lagrange.natDegree_basis (s:=(Finset.univ : Finset (Fin (n+1)))) hi.injOn (Finset.mem_univ i)
  simp only [Finset.card_univ,Fintype.card_fin,Nat.add_sub_cancel] at hd
  have h : (Lagrange.basis Finset.univ α i).leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr (Lagrange.basis_ne_zero hi.injOn (Finset.mem_univ i))
  change (Lagrange.basis Finset.univ α i).coeff (Lagrange.basis Finset.univ α i).natDegree ≠ 0 at h
  rwa [hd] at h

theorem short_moment_kernel_exact_0245 {K : Type*} [Field K] {n : ℕ}
    (α : Fin (n+1) → K) (hi : Function.Injective α) (r : Fin (n+1)) :
    (∑ i, α i ^ (r : ℕ) * shortMomentKernel0245 α i) =
      if n = (r : ℕ) then 1 else 0 := by
  have hd : ((X : K[X]) ^ (r : ℕ)).degree < (Finset.univ : Finset (Fin (n+1))).card := by
    rw [Polynomial.degree_X_pow, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast r.isLt
  have h := congrArg (fun f : K[X] => f.coeff n)
    (Lagrange.eq_interpolate (s:=Finset.univ) (v:=α) hi.injOn hd)
  simpa only [Lagrange.interpolate_apply,finsetSum_coeff,coeff_C_mul,eval_pow,eval_X,
    shortMomentKernel0245, coeff_X_pow,eq_comm] using h.symm

#print axioms short_moment_kernel_ne_zero_0245
#print axioms short_moment_kernel_exact_0245
end RectangularH3.X2
