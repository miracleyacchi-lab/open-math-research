import ResearchVerification.Friedland.RectH2.JointEvaluationChart

/-! Original 206ad431 §3.1: a slice satisfying both actual stacked
systems is A_L X B_R^T. Recover X using the selected inverse rows
of the SAME evaluation charts. No extra independent normal entries
are introduced. This file isolates the exact two-sided factorization
before the finite deformation step. -/
namespace ResearchVerification.Friedland.RectH2.ResidualFactorization

open Matrix Module WeightedMoments

section MatrixFactorization
variable {L R A B U V : Type}
variable [Fintype L] [Fintype R] [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B]

omit [Fintype R] in
/-- If each column is in the actual range of A₀, its left inverse
recovers the column with no arbitrary choice of coordinates. -/
theorem reconstruct_columns (A₀ : Matrix L A ℂ) (I₀ : Matrix A L ℂ)
    (M : Matrix L R ℂ) (hI : I₀*A₀=1)
    (hM : ∀ j : R, ∃ v : A → ℂ, A₀.mulVec v=fun i => M i j) :
    A₀*(I₀*M)=M := by
  apply Matrix.ext
  intro i j
  obtain ⟨v,hv⟩ := hM j
  have H : A₀.mulVec (I₀.mulVec (A₀.mulVec v)) = A₀.mulVec v := by
    have hinner : I₀.mulVec (A₀.mulVec v) = v := by
      rw [Matrix.mulVec_mulVec,hI,Matrix.one_mulVec]
    rw [hinner]
  rw [hv] at H
  have H' := congrFun H i
  change (∑ k : A,A₀ i k*(∑ l : L,I₀ k l*M l j))=M i j at H'
  simpa only [Matrix.mul_apply] using H'

/-- The two column-range statements, one for M and one for Mᵀ,
give a simultaneous factorization using the actual selected rows. -/
theorem factor_two_sided (A₀ : Matrix L A ℂ) (B₀ : Matrix R B ℂ)
    (I₀ : Matrix A L ℂ) (J₀ : Matrix B R ℂ) (M : Matrix L R ℂ)
    (hI : I₀*A₀=1) (hJ : J₀*B₀=1)
    (hL : ∀ j : R, ∃ v : A → ℂ, A₀.mulVec v=fun i => M i j)
    (hR : ∀ i : L, ∃ v : B → ℂ, B₀.mulVec v=fun j => M i j) :
    ∃ X : Matrix A B ℂ, M=A₀*X*B₀.transpose := by
  have hleft := reconstruct_columns A₀ I₀ M hI hL
  have hrightT := reconstruct_columns B₀ J₀ M.transpose hJ hR
  have hright : (M*J₀.transpose)*B₀.transpose=M := by
    simpa only [Matrix.transpose_mul,Matrix.transpose_transpose] using
      congrArg (fun N : Matrix R L ℂ => N.transpose) hrightT
  refine ⟨I₀*M*J₀.transpose,?_⟩
  calc
    M = (M*J₀.transpose)*B₀.transpose := hright.symm
    _ = (A₀*(I₀*M)*J₀.transpose)*B₀.transpose := by rw [hleft]
    _ = A₀*(I₀*M*J₀.transpose)*B₀.transpose := by
      simp only [Matrix.mul_assoc]

/-- Translate stacked equations to the two genuine range statements.
The two kernels have already been identified by the actual charts. -/
theorem factor_of_stacked (P : Matrix U L ℂ) (Q : Matrix V R ℂ)
    (A₀ : Matrix L A ℂ) (B₀ : Matrix R B ℂ)
    (I₀ : Matrix A L ℂ) (J₀ : Matrix B R ℂ) (M : Matrix L R ℂ)
    (hI : I₀*A₀=1) (hJ : J₀*B₀=1)
    (hPL : LinearMap.ker P.mulVecLin=LinearMap.range A₀.mulVecLin)
    (hQR : LinearMap.ker Q.mulVecLin=LinearMap.range B₀.mulVecLin)
    (hPM : P*M=0) (hQM : Q*M.transpose=0) :
    ∃ X : Matrix A B ℂ, M=A₀*X*B₀.transpose := by
  apply factor_two_sided A₀ B₀ I₀ J₀ M hI hJ
  · intro j
    have hz : (fun i : L => M i j) ∈ LinearMap.ker P.mulVecLin := by
      apply LinearMap.mem_ker.mpr
      funext u
      exact congrArg (fun N : Matrix U R ℂ => N u j) hPM
    rw [hPL] at hz
    exact hz
  · intro i
    have hz : (fun j : R => M i j) ∈ LinearMap.ker Q.mulVecLin := by
      apply LinearMap.mem_ker.mpr
      funext v
      exact congrArg (fun N : Matrix V L ℂ => N v i) hQM
    rw [hQR] at hz
    exact hz

end MatrixFactorization

section Actual
variable {G H N O : Type} [Fintype G] [DecidableEq G]
  [Fintype H] [DecidableEq H] [Fintype N] [DecidableEq N]
  [Fintype O] [DecidableEq O]

omit [DecidableEq O] in
/-- Specialization to the original weighted-moment charts, allowing
the already chosen common node labels. -/
theorem actual_factorization (s : G → ℕ) (t : H → ℕ)
    (x : N → ℂ) (y : O → ℂ) (alpha : N → G → ℂ) (beta : O → H → ℂ)
    (V : Matrix (Index s 1) N ℂ) (W : Matrix (Index t 0) O ℂ)
    (hV : V*evaluation s 1 x alpha=1)
    (hW : W*evaluation t 0 y beta=1)
    (hL : LinearMap.ker (LeftStackedRank.leftStack s x V).mulVecLin =
      LinearMap.range (columns s 1 x alpha).mulVecLin)
    (hR : LinearMap.ker (RightStackedRank.rightStack t y beta).mulVecLin =
      LinearMap.range (projection t 0 W).transpose.mulVecLin)
    (M : Matrix N O ℂ)
    (hPM : LeftStackedRank.leftStack s x V*M=0)
    (hQM : RightStackedRank.rightStack t y beta*M.transpose=0) :
    ∃ X : Matrix (Input s) (Output t) ℂ,
      M=columns s 1 x alpha*X*projection t 0 W := by
  have hI := LeftKernel.columns_left_inverse s 1 x alpha V hV
  have H := RightStackedRank.selected_inverse t y beta W hW
    (rowIndex t 0) (row_injective t 0)
  have hJ : ((evaluation t 0 y beta).submatrix id (rowIndex t 0)).transpose *
      (projection t 0 W).transpose=1 := by
    simpa only [Matrix.transpose_mul,Matrix.transpose_one,projection] using
      congrArg (fun M : Matrix (Output t) (Output t) ℂ => M.transpose) H
  obtain ⟨X,hX⟩ := factor_of_stacked (LeftStackedRank.leftStack s x V)
    (RightStackedRank.rightStack t y beta)
    (columns s 1 x alpha) (projection t 0 W).transpose
    (V.submatrix (colIndex s 1) id)
    ((evaluation t 0 y beta).submatrix id (rowIndex t 0)).transpose
    M hI hJ hL hR hPM hQM
  exact ⟨X,by simpa only [Matrix.transpose_transpose] using hX⟩

/-- Original 206ad431 §3.1–3.2: eliminate the residual slice using the
same left/right charts, the actual Laurent projection, and the shared
diagonal test. The scalar test is required only on the paired path
kernel; it is not assumed injective on arbitrary matrices. -/
theorem residual_zero_of_projection_and_diagonal
    (s : G → ℕ) (t : H → ℕ)
    (x : N → ℂ) (y : O → ℂ) (alpha : N → G → ℂ) (beta : O → H → ℂ)
    (V : Matrix (Index s 1) N ℂ) (W : Matrix (Index t 0) O ℂ)
    (hV : V*evaluation s 1 x alpha=1)
    (hW : W*evaluation t 0 y beta=1)
    (hx : ∀ n,x n≠0) (hy : ∀ j,y j≠0)
    (hL : LinearMap.ker (LeftStackedRank.leftStack s x V).mulVecLin =
      LinearMap.range (columns s 1 x alpha).mulVecLin)
    (hR : LinearMap.ker (RightStackedRank.rightStack t y beta).mulVecLin =
      LinearMap.range (projection t 0 W).transpose.mulVecLin)
    (d : O → N)
    (hsep : ∀ X : ActualSupportRank.Residual s t,
      (∀ j : O, (columns s 1 x alpha*X.val*projection t 0 W) (d j) j=0) →
      X=0)
    (M : Matrix N O ℂ)
    (hPM : LeftStackedRank.leftStack s x V*M=0)
    (hQM : RightStackedRank.rightStack t y beta*M.transpose=0)
    (hproj : projection s 1 V*LaurentProjection.laurentWeight x y M*
      columns t 0 y beta=0)
    (hdiag : ∀ j : O,M (d j) j=0) : M=0 := by
  obtain ⟨X,hX⟩ := actual_factorization s t x y alpha beta V W hV hW
    hL hR M hPM hQM
  have hp : ActualPathBlocks.paired s t X=0 := by
    rw [hX, ActualPathBlocks.actual_projected_paired s t x y alpha beta V W
      hV hW hx hy X] at hproj
    exact hproj
  let Z : ActualSupportRank.Residual s t :=
    ⟨X, LinearMap.mem_ker.mpr hp⟩
  have hz : Z=0 := by
    apply hsep
    intro j
    change (columns s 1 x alpha*X*projection t 0 W) (d j) j=0
    rw [← hX]
    exact hdiag j
  have hz' : X=0 := congrArg Subtype.val hz
  rw [hX,hz',Matrix.mul_zero,Matrix.zero_mul]

omit [DecidableEq G] [DecidableEq H] in
/-- The literal shared-label tests are unchanged when the left evaluation
matrix is indexed by its prescribed finite chart coordinates. -/
theorem diagonal_reindex {J : Type}
    (s : G → ℕ) (t : H → ℕ)
    (e : PolynomialRightChart.Nodes t ⊕ J ≃ Index s 1)
    (z : PolynomialRightChart.Nodes t ⊕ J → ℂ)
    (a : SharedWeightOpen.Alpha (PolynomialRightChart.Nodes t) J G → ℂ)
    (W : Matrix (Index t 0) (PolynomialRightChart.Nodes t) ℂ)
    (X : Matrix (Input s) (Output t) ℂ)
    (j : PolynomialRightChart.Nodes t) :
    (columns s 1 (z ∘ e.symm) (LeftRankOpen.leftAlpha s e a)*X*
      projection t 0 W) (e (.inl j)) j =
    (columns s 1 z (fun n g => a (n,g))*X*
      projection t 0 W) (.inl j) j := by
  classical
  have h (k : Input s) :
      columns s 1 (z ∘ e.symm) (LeftRankOpen.leftAlpha s e a) (e (.inl j)) k =
      columns s 1 z (fun n g => a (n,g)) (.inl j) k := by
    simp only [columns,Matrix.submatrix_apply,id_eq,evaluation,
      Function.comp_apply,LeftRankOpen.leftAlpha,Equiv.symm_apply_apply]
  rw [Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_apply,Matrix.mul_apply]
  simp only [h]

/-- Original 206ad431 §3: choose the actual common node and weight tuple
before the arbitrary slice. On this tuple the two stacked equations,
Laurent projection and literal shared diagonal force the slice to vanish.
The path and dimension bounds are the original hypotheses. -/
theorem exists_residual_elimination_chart {J : Type} [Fintype J]
    (s : G → ℕ) (t : H → ℕ)
    (e : PolynomialRightChart.Nodes t ⊕ J ≃ Index s 1)
    (hcap : ∀ g h, s g-t h≤3*t h+1)
    (hdim : finrank ℂ (ActualSupportRank.Residual s t)≤
      Fintype.card (PolynomialRightChart.Nodes t)) :
    ∃ p : PolynomialRightChart.Param t → ℂ,
      MvPolynomial.eval p (RegularRightChart.regularPoly t)≠0 ∧
      ∃ z : PolynomialRightChart.Nodes t ⊕ J → ℂ, Function.Injective z ∧
        (∀ i,z i≠0) ∧ (∀ i,z (.inl i)=PolynomialRightChart.node t p i) ∧
      ∃ a : SharedWeightOpen.Alpha (PolynomialRightChart.Nodes t) J G → ℂ,
      ∃ V : Matrix (Index s 1) (Index s 1) ℂ,
        V*evaluation s 1 (z ∘ e.symm) (LeftRankOpen.leftAlpha s e a)=1 ∧
        (LeftStackedRank.leftStack s (z ∘ e.symm) V).rank =
          2*Fintype.card (Output s) ∧
        ∀ M : Matrix (Index s 1) (PolynomialRightChart.Nodes t) ℂ,
          LeftStackedRank.leftStack s (z ∘ e.symm) V*M=0 →
          RightStackedRank.rightStack t (PolynomialRightChart.node t p)
            (PolynomialRightChart.weight t p)*M.transpose=0 →
          projection s 1 V*
            LaurentProjection.laurentWeight (z ∘ e.symm)
              (PolynomialRightChart.node t p) M*
            columns t 0 (PolynomialRightChart.node t p)
              (PolynomialRightChart.weight t p)=0 →
          (∀ j : PolynomialRightChart.Nodes t,M (e (.inl j)) j=0) →
          M=0 := by
  classical
  obtain ⟨p,hp,z,hzi,hzn,hze,a,V,hV,hr,hL,hR,hsep⟩ :=
    JointEvaluationChart.exists_joint_chart s t e hcap hdim
  have hW := RegularRightChart.canonical_left_inverse t p hp
  have hn := ((RegularRightChart.regular_iff t p).mp hp).1
  refine ⟨p,hp,z,hzi,hzn,hze,a,V,hV,hr,?_⟩
  intro M hPM hQM hproj hdiag
  apply residual_zero_of_projection_and_diagonal s t (z ∘ e.symm)
    (PolynomialRightChart.node t p) (LeftRankOpen.leftAlpha s e a)
    (PolynomialRightChart.weight t p) V (RegularRightChart.canonicalInverse t p)
    hV hW (fun i => hzn (e.symm i)) hn hL hR (fun j => e (.inl j))
    _ M hPM hQM hproj hdiag
  intro X hX
  apply hsep X
  intro j
  rw [← diagonal_reindex s t e z a (RegularRightChart.canonicalInverse t p) X.val j]
  exact hX j

end Actual

#print axioms reconstruct_columns
#print axioms factor_two_sided
#print axioms factor_of_stacked
#print axioms actual_factorization
#print axioms residual_zero_of_projection_and_diagonal
#print axioms diagonal_reindex
#print axioms exists_residual_elimination_chart
end ResearchVerification.Friedland.RectH2.ResidualFactorization
