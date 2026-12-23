import FourPairedDiag1550
import FourPairedLeading1550
namespace RectangularH3.Four.V24
open Matrix Polynomial
open scoped BigOperators Matrix Polynomial
noncomputable section

def pairedDiagScalar1550 {l:ℕ} {d:Fin l→ℕ}
    (t:∀j,Fin (d j)→ℂ) (α:Fin l→ℂ) (j:Fin l) : ℂ[X] :=
  C (α j)*(∏ i:Fin (d j),(X-C (t j i)))

theorem paired_diag_scalar_degree1550 {l:ℕ} {d:Fin l→ℕ}
    (t:∀j,Fin (d j)→ℂ) (α:Fin l→ℂ) (hα:∀j,α j≠0) (j:Fin l) :
    pairedDiagScalar1550 t α j≠0 ∧
    natDegree (pairedDiagScalar1550 t α j)=d j ∧
    leadingCoeff (pairedDiagScalar1550 t α j)=α j := by
  let H:ℂ[X]:=∏ i:Fin (d j),(X-C (t j i))
  have hH:H.Monic:=monic_prod_X_sub_C (t j) Finset.univ
  refine ⟨mul_ne_zero (C_ne_zero.mpr (hα j)) hH.ne_zero,?_,?_⟩
  · change natDegree (C (α j)*H)=d j
    rw [natDegree_C_mul (hα j)]
    simp [H]
  · exact hH.leadingCoeff_C_mul _

/-- Normalize each coordinate's root polynomial to constant 1. All
chosen roots are nonzero, so no added dependence or root is needed. -/
def pairedDiagNormalize1550 {l:ℕ} {d:Fin l→ℕ} (t:∀j,Fin (d j)→ℂ) (j:Fin l) : ℂ :=
  (∏ i:Fin (d j),(-t j i))⁻¹

theorem paired_diag_normalize1550 {l:ℕ} {d:Fin l→ℕ} (t:∀j,Fin (d j)→ℂ)
    (ht:∀j i,t j i≠0) (j:Fin l) :
    pairedDiagNormalize1550 t j≠0 ∧
      (pairedDiagScalar1550 t (pairedDiagNormalize1550 t) j).coeff 0=1 := by
  have hP : (∏ i:Fin (d j),(-t j i))≠0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _=>neg_ne_zero.mpr (ht j i))
  refine ⟨inv_ne_zero hP,?_⟩
  rw [coeff_zero_eq_eval_zero]
  simp [pairedDiagScalar1550,pairedDiagNormalize1550,eval_prod,hP]

#print axioms paired_diag_scalar_degree1550
#print axioms paired_diag_normalize1550
end
end RectangularH3.Four.V24
