import FourPairedRootTests1550
import FourPairedTail1550
namespace RectangularH3.Four.V24
open Matrix Polynomial
open scoped Matrix BigOperators
noncomputable section

/-- Actual diagonal polynomial evaluation, in original factor columns. -/
theorem paired_diag_eval_matrix1630 {l:ℕ} {d:Fin l→ℕ}
    (t:∀j,Fin (d j)→ℂ) (α:Fin l→ℂ) (s:ℂ) :
    (pairedDiag1550 t α).map (evalRingHom s)=
      Matrix.diagonal (fun j=>α j*(∏ i:Fin (d j),(s-t j i))) := by
  classical
  ext i j
  by_cases h:i=j
  · subst j
    simp [pairedDiag1550,eval_prod]
  · simp [pairedDiag1550,h]

theorem paired_diag_eval_det1630 {l:ℕ} {d:Fin l→ℕ}
    (t:∀j,Fin (d j)→ℂ) (α:Fin l→ℂ) (hα:∀j,α j≠0) (s:ℂ)
    (h:∀j i,s≠t j i) :
    ((pairedDiag1550 t α).map (evalRingHom s)).det≠0 := by
  classical
  rw [paired_diag_eval_matrix1630,Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr (fun j _ => mul_ne_zero (hα j)
    (Finset.prod_ne_zero_iff.mpr (fun i _=>sub_ne_zero.mpr (h j i))))

theorem paired_diag_eval_zero_iff1630 {l:ℕ} {d:Fin l→ℕ}
    (t:∀j,Fin (d j)→ℂ) (α:Fin l→ℂ) (hα:∀j,α j≠0) (s:ℂ) (j:Fin l) :
    α j*(∏ i:Fin (d j),(s-t j i))=0 ↔ ∃i,s=t j i := by
  classical
  rw [mul_eq_zero]
  simp [hα j,Finset.prod_eq_zero_iff,sub_eq_zero]

/-- q≥2 extra test: actual repeated left-factor root has its stationary
tail coordinate. This is the extra test (not the retained ordinary
root label). Its restriction to the last δ coordinates is identity. -/
theorem paired_left_tail_covectors1630 {l δ:ℕ} (hδ:δ≤l)
    (J:Fin δ↪Fin l) (hJ:∀s,(J s).val=l-δ+s.val) :
    Function.Injective
      (Matrix.of (fun i j=> (Pi.single (M:=fun _ : Fin l=>ℂ) (J i) (1:ℂ)) (pairedTailIndex1550 hδ j))).mulVec := by
  classical
  have hIndex(s:Fin δ):J s=pairedTailIndex1550 hδ s:=Fin.ext (hJ s)
  have hI : Matrix.of (fun i j=>(Pi.single (M:=fun _ : Fin l=>ℂ) (J i) (1:ℂ)) (pairedTailIndex1550 hδ j))=1 := by
    ext i j
    change (Pi.single (M:=fun _ : Fin l=>ℂ) (J i) (1:ℂ)) (pairedTailIndex1550 hδ j)=(1:Matrix (Fin δ) (Fin δ) ℂ) i j
    rw [←hIndex j]
    simp [Pi.single_apply,J.injective.eq_iff,Matrix.one_apply,eq_comm]
  rw [hI]
  intro x y h
  simpa using h

/-- The actual product polynomial evaluated at a repeated L root:
the vanishing coordinates, counted separately even when the same
evaluation value occurs twice, characterize the full real image. -/
theorem paired_product_left_eval1630 {l:ℕ} {dL dR:Fin l→ℕ}
    (tL:∀j,Fin (dL j)→ℂ) (tR:∀j,Fin (dR j)→ℂ) (αL αR:Fin l→ℂ)
    (B:Matrix (Fin l) (Fin l) ℂ[X]) (hαL:∀j,αL j≠0) (hαR:∀j,αR j≠0)
    (s:ℂ) (hB: (B.map (evalRingHom s)).det≠0) (hR:∀j i,s≠tR j i)
    (f:Fin l→ℂ) :
    (∃u,((pairedDiag1550 tL αL*B*pairedDiag1550 tR αR).map (evalRingHom s)).mulVec u=f)
      ↔ ∀j,(∃i,s=tL j i)→f j=0 := by
  classical
  let C:=B.map (evalRingHom s)*(pairedDiag1550 tR αR).map (evalRingHom s)
  have hC:C.det≠0 := by
    dsimp [C]
    rw [Matrix.det_mul]
    exact mul_ne_zero hB (paired_diag_eval_det1630 tR αR hαR s hR)
  have hmap : (pairedDiag1550 tL αL*B*pairedDiag1550 tR αR).map (evalRingHom s)=
      (1:Matrix (Fin l) (Fin l) ℂ)*Matrix.diagonal (fun j=>αL j*(∏ i:Fin (dL j),(s-tL j i)))*C := by
    rw [Matrix.map_mul,Matrix.map_mul,paired_diag_eval_matrix1630,one_mul]
    simp only [C,Matrix.mul_assoc]
  rw [hmap,paired_eval_sandwich1550 _ _ _ (by simp) hC, inv_one,Matrix.one_mulVec,
    paired_eval_diag_image1550]
  constructor
  · intro h j hj
    apply h j
    exact (paired_diag_eval_zero_iff1630 tL αL hαL s j).mpr hj
  · intro h j hj
    apply h j
    exact (paired_diag_eval_zero_iff1630 tL αL hαL s j).mp hj

#print axioms paired_diag_eval_matrix1630
#print axioms paired_diag_eval_det1630
#print axioms paired_diag_eval_zero_iff1630
#print axioms paired_left_tail_covectors1630
#print axioms paired_product_left_eval1630
end
end RectangularH3.Four.V24
