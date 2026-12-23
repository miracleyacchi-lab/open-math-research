import Target
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
namespace RectangularH3.Four.V24
open scoped BigOperators Matrix Polynomial
open Polynomial
noncomputable section

/-- Literal V24 matrix I+S diag(X^d), S a scaled permutation.
d is q on the first ℓ-v coordinates, q+1 on the last v. -/
def cyclicPolyMatrix1338 {l : ℕ} (π : Equiv.Perm (Fin l))
    (β : Fin l→ℂ) (d : Fin l→ℕ) : Matrix (Fin l) (Fin l) ℂ[X] :=
  (1 : Matrix (Fin l) (Fin l) ℂ[X]) + Matrix.of (fun i j=>if i=π j then C (β j)*X^(d j) else 0)

theorem cyclic_poly_mulVec_at1338 {l : ℕ} (π : Equiv.Perm (Fin l))
    (β : Fin l→ℂ) (d : Fin l→ℕ) (g : Fin l→ℂ[X]) (j : Fin l) :
    ((cyclicPolyMatrix1338 π β d)*ᵥg) (π j)=
      g (π j)+(C (β j)*X^(d j))*g j := by
  classical
  unfold cyclicPolyMatrix1338
  rw [Matrix.add_mulVec,Matrix.one_mulVec,Pi.add_apply]
  congr 1
  change (∑ i : Fin l,(if π j=π i then C (β i)*X^(d i) else 0)*g i)=_
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hne
    have h' : π j≠π i := fun h=>hne ((π.injective h).symm)
    rw [if_neg h',zero_mul]
  · simp

/-- The shifted leading columns are independent.  The actual weighted
permutation implies each nonzero g_j has degree < N-d_j. This covers
the degree-zero/zero-column edge cases without signed subtraction. -/
theorem cyclic_poly_degree_bound1338 {l N : ℕ}
    (π : Equiv.Perm (Fin l)) (β : Fin l→ℂ) (d : Fin l→ℕ)
    (hβ : ∀ j, β j≠0) (hd : ∀ j,0<d j)
    (g : Fin l→ℂ[X])
    (hf : ∀ i, ((cyclicPolyMatrix1338 π β d)*ᵥ g) i=0 ∨
      natDegree (((cyclicPolyMatrix1338 π β d)*ᵥ g) i)<N) :
    ∀ j, g j≠0 → natDegree (g j)+d j<N := by
  classical
  intro j hj
  by_contra! H
  let μ (i : Fin l) : ℕ := if g i=0 then 0 else natDegree (g i)+d i
  have hμ : μ j=natDegree (g j)+d j := if_neg hj
  have hjpos : 0<μ j := by rw [hμ]; have := hd j;omega
  obtain ⟨i,_,hmax⟩:=Finset.exists_max_image Finset.univ μ ⟨j,Finset.mem_univ j⟩
  have hji := hmax j (Finset.mem_univ j)
  have hipos : 0<μ i := by omega
  have hi : g i≠0 := by
    intro h
    have hh : μ i=0 := if_pos h
    omega
  have hμi : μ i=natDegree (g i)+d i := if_neg hi
  let v : ℂ[X] := C (β i)*X^(d i)*g i
  have hv : v≠0 := mul_ne_zero (mul_ne_zero (C_ne_zero.mpr (hβ i)) (pow_ne_zero _ X_ne_zero)) hi
  have hvdeg : natDegree v=μ i := by
    unfold v
    rw [natDegree_mul (mul_ne_zero (C_ne_zero.mpr (hβ i)) (pow_ne_zero _ X_ne_zero)) hi,
      natDegree_C_mul_X_pow _ _ (hβ i), hμi, Nat.add_comm]
  have hsmall : natDegree (g (π i))<μ i := by
    by_cases hz : g (π i)=0
    · rw [hz,natDegree_zero]
      exact hipos
    · have hh := hmax (π i) (Finset.mem_univ _)
      have he : μ (π i)=natDegree (g (π i))+d (π i) := if_neg hz
      rw [he] at hh
      have := hd (π i)
      omega
  have hdeg : natDegree (((cyclicPolyMatrix1338 π β d)*ᵥ g) (π i))=μ i := by
    rw [cyclic_poly_mulVec_at1338]
    change natDegree (g (π i)+v)=μ i
    rw [natDegree_add_eq_right_of_natDegree_lt (by rw [hvdeg]; exact hsmall),hvdeg]
  rcases hf (π i) with hzero|hless
  · rw [hzero,natDegree_zero] at hdeg
    omega
  · rw [hdeg] at hless
    omega

#print axioms cyclic_poly_mulVec_at1338
#print axioms cyclic_poly_degree_bound1338
end
end RectangularH3.Four.V24
