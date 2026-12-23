import PaperActualKernelGuard1550

namespace RectangularH3.PaperPencil
open Matrix Module MvPolynomial RectangularH3.SharedSpine.Literal
noncomputable section
variable {M N S I : Type} [Fintype M] [Fintype N] [Fintype I]
variable {Row Col : I→Type} [∀i,Fintype (Row i)] [∀i,Fintype (Col i)]

/-- Simultaneous original support/owner/record rank conditions.
The previously constructed polynomial kernel connection is used
to combine actual witnesses, not to combine arbitrary open sets
whose common parameter space has not been established. -/
theorem paper_actual_kernel_rank_tests1550
    (A : Matrix M N (MvPolynomial S ℂ)) (mu : ℕ)
    (hMax : ∀u : S→ℂ,(A.map (eval u)).rank≤mu)
    (q : MvPolynomial (S⊕N) ℂ) (hq : paperKernelHit1550 A mu q)
    (probe : ∀i,Matrix (Row i) (Col i) (MvPolynomial (S⊕N) ℂ))
    (lower : I→ℕ)
    (hTest : ∀i,∃ (u : S→ℂ) (F : N→ℂ),
      (A.map (eval u)).rank=mu ∧ (A.map (eval u))*ᵥ F=0 ∧
      ((probe i).map (eval (Sum.elim u F))).rank = lower i) :
    ∃ (u : S→ℂ) (F : N→ℂ),
      (A.map (eval u)).rank=mu ∧ (A.map (eval u))*ᵥ F=0 ∧
      eval (Sum.elim u F) q≠0 ∧
      ∀i,lower i≤((probe i).map (eval (Sum.elim u F))).rank := by
  classical
  have hP (i : I) : ∃ R : MvPolynomial (S⊕N) ℂ,
      paperKernelHit1550 A mu R ∧
      ∀ u F,eval (Sum.elim u F) R≠0→lower i≤((probe i).map (eval (Sum.elim u F))).rank := by
    obtain ⟨u,F,hr,hf,hp⟩ := hTest i
    obtain ⟨I',J',hJ',eR,eC,hDet⟩ := actual_matrix_rank_coordinate_pivot _ (lower i) hp
    let R := ((probe i).submatrix (fun t=>eR (.inl t)) (fun t=>eC (.inl t))).det
    have hR (u : S→ℂ) (F : N→ℂ) :
        eval (Sum.elim u F) R =
          (((probe i).map (eval (Sum.elim u F))).submatrix
            (fun t=>eR (.inl t)) (fun t=>eC (.inl t))).det := (eval (Sum.elim u F)).map_det _
    refine ⟨R,⟨u,F,hr,hf,by rwa [hR]⟩,?_⟩
    intro v G h
    have hl := Matrix.rank_submatrix_le ((probe i).map (eval (Sum.elim v G)))
      (fun t=>eR (.inl t)) (fun t=>eC (.inl t))
    rwa [Matrix.rank_of_det_ne_zero (hR v G ▸ h),Fintype.card_fin] at hl
  choose R hHit hLower using hP
  have hProd (s : Finset I) : paperKernelHit1550 A mu (q*∏i∈s,R i) := by
    induction s using Finset.induction_on with
    | empty => simpa using hq
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha,mul_left_comm]
      exact paper_actual_kernel_test_product1550 A mu hMax (R a) _ (hHit a) ih
  obtain ⟨u,F,hr,hf,hNZ⟩ := hProd Finset.univ
  rw [map_mul,map_prod,mul_ne_zero_iff] at hNZ
  refine ⟨u,F,hr,hf,hNZ.1,fun i=>hLower i u F ?_⟩
  exact Finset.prod_ne_zero_iff.mp hNZ.2 i (Finset.mem_univ _)

#print axioms paper_actual_kernel_rank_tests1550
end
end RectangularH3.PaperPencil
