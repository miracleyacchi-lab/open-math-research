import FourPairedFactorEval1630
import FourPairedScaleTail1630
import FourPairedProduct1550
namespace RectangularH3.Four.V24
open Matrix Polynomial
open scoped Matrix BigOperators
noncomputable section

/-- A B-column root at a different value from every L/R root.  Pull back
the actual central left covector through the invertible L(s).  This
covers precisely the same matrix as the full repeated product image. -/
theorem paired_product_middle_eval1630 {l:ℕ} {dL dR:Fin l→ℕ}
    (tL:∀j,Fin (dL j)→ℂ) (tR:∀j,Fin (dR j)→ℂ)
    (αL αR:Fin l→ℂ) (B:Matrix (Fin l) (Fin l) ℂ[X])
    (hαL:∀j,αL j≠0) (hαR:∀j,αR j≠0)
    (s:ℂ) (hL:∀j i,s≠tL j i) (hR:∀j i,s≠tR j i)
    (ζ f:Fin l→ℂ)
    (hB:∀u:Fin l→ℂ,(∃x,(B.map (evalRingHom s)).mulVec x=u)↔dotProduct ζ u=0) :
    (∃u,((pairedDiag1550 tL αL*B*pairedDiag1550 tR αR).map (evalRingHom s)).mulVec u=f) ↔
      dotProduct (ζ ᵥ* ((pairedDiag1550 tL αL).map (evalRingHom s))⁻¹) f=0 := by
  classical
  rw [Matrix.map_mul,Matrix.map_mul]
  exact paired_eval_single_test1550 _ _ _ f ζ
    (paired_diag_eval_det1630 tL αL hαL s hL)
    (paired_diag_eval_det1630 tR αR hαR s hR) hB

/-- At a repeated R root the preceding L*B is invertible; each actual
zero row is read by a separate row of adjugate (L*B)(s).
Adjugate rather than inverse is used so that the common nonzero
tail-restriction witness is literally the same polynomial matrix. -/
theorem paired_product_right_eval1630 {l:ℕ} {dL dR:Fin l→ℕ}
    (tL:∀j,Fin (dL j)→ℂ) (tR:∀j,Fin (dR j)→ℂ)
    (αL αR:Fin l→ℂ) (B:Matrix (Fin l) (Fin l) ℂ[X])
    (hαL:∀j,αL j≠0) (hαR:∀j,αR j≠0)
    (s:ℂ) (hL:∀j i,s≠tL j i) (hB:(B.map (evalRingHom s)).det≠0)
    (f:Fin l→ℂ) :
    let A:=((pairedDiag1550 tL αL*B).map (evalRingHom s))
    (∃u,((pairedDiag1550 tL αL*B*pairedDiag1550 tR αR).map (evalRingHom s)).mulVec u=f) ↔
      ∀j,(∃i,s=tR j i)→dotProduct (fun x=>A.adjugate j x) f=0 := by
  classical
  dsimp only
  let A:=((pairedDiag1550 tL αL*B).map (evalRingHom s))
  have hA:A.det≠0 := by
    change ((pairedDiag1550 tL αL*B).map (evalRingHom s)).det≠0
    rw [Matrix.map_mul,Matrix.det_mul]
    exact mul_ne_zero (paired_diag_eval_det1630 tL αL hαL s hL) hB
  have hmap : ((pairedDiag1550 tL αL*B*pairedDiag1550 tR αR).map (evalRingHom s))=
      A*Matrix.diagonal (fun j=>αR j*(∏ i:Fin (dR j),(s-tR j i)))*1 := by
    rw [Matrix.map_mul,paired_diag_eval_matrix1630,mul_one]
  rw [hmap,paired_eval_diag_tests1550 _ _ _ f hA (by simp)]
  constructor
  · intro h j hj
    apply (paired_adjugate_test1630 A hA j f).mpr
    exact h j ((paired_diag_eval_zero_iff1630 tR αR hαR s j).mpr hj)
  · intro h j hj
    apply (paired_adjugate_test1630 A hA j f).mp
    exact h j ((paired_diag_eval_zero_iff1630 tR αR hαR s j).mp hj)

#print axioms paired_product_middle_eval1630
#print axioms paired_product_right_eval1630
end
end RectangularH3.Four.V24
