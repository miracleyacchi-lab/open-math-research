import FourPolyMatrixImage1338
namespace RectangularH3.Four.V24
open Matrix Polynomial
open scoped BigOperators Matrix Polynomial
noncomputable section

/-- Diagonal polynomial factor with a separate root list on each
coordinate; the same root is deliberately allowed on different
coordinates. This is the repeated-root case, not the determinant
simple-root theorem. -/
def pairedDiag1550 {l:ℕ} {d:Fin l→ℕ}
    (t:∀j,Fin (d j)→ℂ) (α:Fin l→ℂ) : Matrix (Fin l) (Fin l) ℂ[X] :=
  Matrix.diagonal (fun j=>C (α j)*(∏ i : Fin (d j), (X-C (t j i))))

theorem paired_diag_eval_action1550 {l:ℕ} {d:Fin l→ℕ}
    (t:∀j,Fin (d j)→ℂ) (α:Fin l→ℂ) (s:ℂ) (u:Fin l→ℂ) (j:Fin l) :
    ((pairedDiag1550 t α).map (evalRingHom s) *ᵥ u) j =
      (α j*(∏ i : Fin (d j), (s-t j i)))*u j := by
  classical
  simp [pairedDiag1550,Matrix.mulVec,dotProduct,Matrix.diagonal_apply,apply_ite,Polynomial.eval_prod]

/-- Each coordinate divides by its own list of distinct roots even if
the full diagonal determinant has repeated roots. -/
theorem paired_diag_image1550 {l:ℕ} {d:Fin l→ℕ}
    (t:∀j,Fin (d j)→ℂ) (α:Fin l→ℂ)
    (ht:∀j,Function.Injective (t j)) (hα:∀j,α j≠0)
    (f:Fin l→ℂ[X]) (hEval:∀j i,(f j).eval (t j i)=0) :
    ∃g:Fin l→ℂ[X],(pairedDiag1550 t α).mulVec g=f := by
  classical
  have hdiv (j:Fin l) : (∏ i : Fin (d j), (X-C (t j i))) ∣ f j := by
    apply Finset.prod_dvd_of_coprime
    · intro i _ k _ hne
      exact pairwise_coprime_X_sub_C (ht j) hne
    · intro i _
      exact dvd_iff_isRoot.mpr (hEval j i)
  have htdiv (j:Fin l) : (C (α j)*(∏ i : Fin (d j), (X-C (t j i)))) ∣ f j := by
    obtain ⟨g,hg⟩:=hdiv j
    refine ⟨C (α j)⁻¹*g,?_⟩
    have hunit : C (α j)*C (α j)⁻¹=1 := by
      rw [←map_mul,mul_inv_cancel₀ (hα j),map_one]
    rw [hg]
    calc
      _ = (C (α j)*C (α j)⁻¹)*((∏ i : Fin (d j), (X-C (t j i)))*g) := by rw [hunit,one_mul]
      _ = _ := by ring
  choose g hg using htdiv
  refine ⟨g,?_⟩
  funext j
  rw [pairedDiag1550,Matrix.mulVec_diagonal]
  exact (hg j).symm

/-- If none of a diagonal factor's coordinate roots equals s, evaluation
is injective on the whole physical coordinate space. -/
theorem paired_diag_eval_injective1550 {l:ℕ} {d:Fin l→ℕ}
    (t:∀j,Fin (d j)→ℂ) (α:Fin l→ℂ) (hα:∀j,α j≠0)
    (s:ℂ) (hs:∀j i,s≠t j i) :
    Function.Injective ((pairedDiag1550 t α).map (evalRingHom s)).mulVec := by
  intro u v huv
  funext j
  have hh:=congrFun huv j
  rw [paired_diag_eval_action1550,paired_diag_eval_action1550] at hh
  exact mul_left_cancel₀ (mul_ne_zero (hα j)
    (Finset.prod_ne_zero_iff.mpr fun i _=>sub_ne_zero.mpr (hs j i))) hh

#print axioms paired_diag_eval_action1550
#print axioms paired_diag_image1550
#print axioms paired_diag_eval_injective1550
end
end RectangularH3.Four.V24
