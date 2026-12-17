import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Data.Finset.Max

/-! Exact leading-degree bound for G49A §1.2's weighted cyclic sparse matrix.
This is the no-cancellation inference for its (q,q+1) shifted columns. -/
namespace RectangularH3.FirstAxes.SixOne
open Polynomial
noncomputable section
variable {F : Type*} [Field F] {I : Type*} [Fintype I]

private theorem shifted_degree {u : F} (hu : u≠0) (e : ℕ) {g : Polynomial F}
    (hg : g≠0) : (C u * X^e * g).natDegree = e+g.natDegree :=
  (natDegree_mul (mul_ne_zero (C_ne_zero.mpr hu) (pow_ne_zero _ X_ne_zero)) hg).trans
    (by rw [natDegree_C_mul_X_pow _ _ hu])

/-- The equations of (H=I+Soperatorname{diag}(T^{e_j})) imply each of
the claimed coefficient cutoffs, without cancellation assumptions. -/
theorem cyclic_bin_degree
    (next : I → I) (u : I → F) (e : I → ℕ) (hu : ∀ i, u i≠0)
    (he : ∀ i, 0<e i) (f g : I → Polynomial F) {n : ℕ} (hn : 0<n)
    (hf : ∀ i, (f i).natDegree<n)
    (h : ∀ i, f (next i) = g (next i) + C (u i)*X^(e i)*g i) :
    ∀ i, g i=0 ∨ (g i).natDegree + e i < n := by
  have hgl (j : I) : (g j).natDegree<n := by
    by_contra! hbad
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image (Finset.univ : Finset I)
      (fun i => (g i).natDegree) ⟨j,Finset.mem_univ j⟩
    have hj := hi j (Finset.mem_univ j)
    have hnext := hi (next i) (Finset.mem_univ (next i))
    have hgi : g i≠0 := by
      intro hz
      simp [hz] at hj
      omega
    have hd := shifted_degree (hu i) (e i) hgi
    have hlt : (g (next i)).natDegree < (C (u i) * X^(e i) * g i).natDegree := by
      rw [hd]
      have := he i
      omega
    have hff := hf (next i)
    rw [h i, natDegree_add_eq_right_of_natDegree_lt hlt, hd] at hff
    omega
  intro i
  by_cases hgi : g i=0
  · exact Or.inl hgi
  · refine Or.inr ?_
    by_contra! hbad
    have hd := shifted_degree (hu i) (e i) hgi
    have hlt : (g (next i)).natDegree < (C (u i)*X^(e i)*g i).natDegree := by
      rw [hd]
      have := hgl (next i)
      omega
    have hff := hf (next i)
    rw [h i, natDegree_add_eq_right_of_natDegree_lt hlt, hd] at hff
    omega

/-- A bin whose width is no larger than every cyclic column exponent
has no nonzero kernel vector of the form (f=H g). -/
theorem cyclic_short_bin_zero
    (next : I → I) (u : I → F) (e : I → ℕ) (hu : ∀ i, u i≠0)
    (f g : I → Polynomial F) {n : ℕ} (hn : 0<n)
    (hf : ∀ i, (f i).natDegree<n) (he : ∀ i, n≤e i)
    (h : ∀ i, f (next i) = g (next i) + C (u i)*X^(e i)*g i) :
    g=0 := by
  funext i
  rcases cyclic_bin_degree next u e hu (fun j => lt_of_lt_of_le hn (he j))
      f g hn hf h i with hiz|hi
  · exact hiz
  · have := he i
    omega

#print axioms cyclic_bin_degree
#print axioms cyclic_short_bin_zero
end
end RectangularH3.FirstAxes.SixOne
