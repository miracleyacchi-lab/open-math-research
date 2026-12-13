import ResearchVerification.Friedland.RectH2.ResidualFactorization
import ResearchVerification.Friedland.RectH2.ActualNormalProjection

/-! Original 206ad431 §3.1. Construct the true second and third factor
bases by complementary selections of the same invertible evaluation
charts. The left factors are selected columns, the right factors are
selected inverse rows. Their one-sided inverses and annihilators are
literal matrix products, not independent normal entries. -/
namespace ResearchVerification.Friedland.RectH2.ChartFactorBases

open Matrix WeightedMoments

section Selection
variable {I N A B : Type} [Fintype N] [DecidableEq I]

theorem select_product (E : Matrix N I ℂ) (W : Matrix I N ℂ)
    (h : W*E=1) (f : A → I) (g : B → I) (a : A) (b : B) :
    (W.submatrix f id * E.submatrix id g) a b =
      (if f a=g b then 1 else 0) := by
  change (W*E) (f a) (g b)=_
  rw [h,Matrix.one_apply]

theorem select_same [DecidableEq A] (E : Matrix N I ℂ) (W : Matrix I N ℂ)
    (h : W*E=1) (f : A → I) (hf : Function.Injective f) :
    W.submatrix f id * E.submatrix id f=1 := by
  ext a b
  rw [select_product E W h,Matrix.one_apply]
  by_cases hab : a=b
  · subst b
    simp
  · rw [if_neg (fun he => hab (hf he)),if_neg hab]

theorem select_disjoint (E : Matrix N I ℂ) (W : Matrix I N ℂ)
    (h : W*E=1) (f : A → I) (g : B → I)
    (hd : ∀ a b,f a≠g b) :
    W.submatrix f id * E.submatrix id g=0 := by
  ext a b
  rw [select_product E W h,if_neg (hd a b),Matrix.zero_apply]

end Selection

section Index
variable {G : Type}

/-- Exactly the exponents complementary to the selected left
annihilator rows 3a-1. The last column 3s is included. -/
def leftFree (s : G → ℕ) : Output s ⊕ Input s → Index s 1
  | .inl ⟨g,j⟩ => ⟨g,⟨3*j.val+1,by have h := j.isLt; omega⟩⟩
  | .inr j => oneIndex s 1 j

/-- Complement of the right columns of exponent 3a. -/
def rightFree (s : G → ℕ) : Output s ⊕ Input s → Index s 0 :=
  Sum.elim (rowIndex s 0) (oneIndex s 0)

theorem leftFree_injective (s : G → ℕ) : Function.Injective (leftFree s) := by
  rintro (⟨g,a⟩|⟨g,a⟩) (⟨h,b⟩|⟨h,b⟩) he
  · have hg : g=h := congrArg Sigma.fst he
    subst h
    have hv : 3*a.val+1=3*b.val+1 :=
      congrArg (fun i : Index s 1 => i.2.val) he
    have hab : a=b := Fin.ext (by omega)
    subst b
    rfl
  · have hv : 3*a.val+1=3*b.val+2 :=
      congrArg (fun i : Index s 1 => i.2.val) he
    omega
  · have hv : 3*a.val+2=3*b.val+1 :=
      congrArg (fun i : Index s 1 => i.2.val) he
    omega
  · have hg : g=h := congrArg Sigma.fst he
    subst h
    have hv : 3*a.val+2=3*b.val+2 :=
      congrArg (fun i : Index s 1 => i.2.val) he
    have hab : a=b := Fin.ext (by omega)
    subst b
    rfl

theorem rightFree_injective (s : G → ℕ) : Function.Injective (rightFree s) := by
  rintro (⟨g,a⟩|⟨g,a⟩) (⟨h,b⟩|⟨h,b⟩) he
  · have hg : g=h := congrArg Sigma.fst he
    subst h
    have hv : 3*a.val=3*b.val :=
      congrArg (fun i : Index s 0 => i.2.val) he
    have hab : a=b := Fin.ext (by omega)
    subst b
    rfl
  · have hv : 3*a.val=3*b.val+2 :=
      congrArg (fun i : Index s 0 => i.2.val) he
    omega
  · have hv : 3*a.val+2=3*b.val :=
      congrArg (fun i : Index s 0 => i.2.val) he
    omega
  · have hg : g=h := congrArg Sigma.fst he
    subst h
    have hv : 3*a.val+2=3*b.val+2 :=
      congrArg (fun i : Index s 0 => i.2.val) he
    have hab : a=b := Fin.ext (by omega)
    subst b
    rfl

theorem leftFree_disjoint (s : G → ℕ) (a : Output s)
    (b : Output s ⊕ Input s) : rowIndex s 1 a≠leftFree s b := by
  intro he
  rcases b with ⟨g,j⟩|⟨g,j⟩
  · have hv : 3*a.2.val=3*j.val+1 :=
      congrArg (fun i : Index s 1 => i.2.val) he
    omega
  · have hv : 3*a.2.val=3*j.val+2 :=
      congrArg (fun i : Index s 1 => i.2.val) he
    omega

theorem rightFree_disjoint (s : G → ℕ) (a : Output s ⊕ Input s)
    (b : Input s) : rightFree s a≠colIndex s 0 b := by
  intro he
  rcases a with ⟨g,j⟩|⟨g,j⟩
  · have hv : 3*j.val=3*b.2.val+1 :=
      congrArg (fun i : Index s 0 => i.2.val) he
    omega
  · have hv : 3*j.val+2=3*b.2.val+1 :=
      congrArg (fun i : Index s 0 => i.2.val) he
    omega

end Index

section Factors
variable {G N : Type} [Fintype N] [DecidableEq G]

/-- The actual left factors, together with an explicit left inverse. -/
theorem left_factors (s : G → ℕ)
    (x : N → ℂ) (a : N → G → ℂ)
    (W : Matrix (Index s 1) N ℂ)
    (hW : W*evaluation s 1 x a=1) :
    ∃ Y : Matrix N (Output s ⊕ Input s) ℂ,
      ∃ L : Matrix (Output s ⊕ Input s) N ℂ,
        projection s 1 W*Y=0 ∧ L*Y=1 := by
  refine ⟨(evaluation s 1 x a).submatrix id (leftFree s),
    W.submatrix (leftFree s) id,?_,?_⟩
  · exact select_disjoint _ _ hW _ _ (leftFree_disjoint s)
  · exact select_same _ _ hW _ (leftFree_injective s)

/-- The actual right factor transpose, with an explicit right inverse. -/
theorem right_factors (s : G → ℕ)
    (x : N → ℂ) (a : N → G → ℂ)
    (W : Matrix (Index s 0) N ℂ)
    (hW : W*evaluation s 0 x a=1) :
    ∃ Z : Matrix (Output s ⊕ Input s) N ℂ,
      ∃ R : Matrix N (Output s ⊕ Input s) ℂ,
        Z*columns s 0 x a=0 ∧ Z*R=1 := by
  refine ⟨W.submatrix (rightFree s) id,
    (evaluation s 0 x a).submatrix id (rightFree s),?_,?_⟩
  · exact select_disjoint _ _ hW _ _ (rightFree_disjoint s)
  · exact select_same _ _ hW _ (rightFree_injective s)

end Factors

section FreeFactors
variable {G N : Type} [Fintype G] [Fintype N] [DecidableEq G]

/-- A free row map is applied to the actual evaluation inverse.
Selecting columns of the original evaluation chart therefore
reads the exact corresponding entries of F. -/
theorem free_select_columns {K : Type} (s : G → ℕ)
    (x : N → ℂ) (alpha : N → G → ℂ)
    (V : Matrix (Index s 1) N ℂ)
    (hV : V*evaluation s 1 x alpha=1)
    (F : Matrix (Output s) (Index s 1) ℂ) (f : K → Index s 1) :
    (F*V)*(evaluation s 1 x alpha).submatrix id f=F.submatrix id f := by
  classical
  have h : V*(evaluation s 1 x alpha).submatrix id f=
      ActualPathBlocks.selector f := by
    ext i j
    change (V*evaluation s 1 x alpha) i (f j)=
      if i=f j then 1 else 0
    rw [hV,Matrix.one_apply]
  rw [Matrix.mul_assoc,h]
  ext i j
  exact ActualPathBlocks.right_select F f i j

/-- Construct the genuine left factor basis after modifying the
free rows F. In evaluation coordinates subtract from each complementary
column its actual F-value times the original selected columns.
Since F is the identity on rowIndex, the corrected factors are
annihilated by F V. The selected complementary inverse rows remain
a literal left inverse. No rank-only existential factors are used. -/
theorem free_left_factors (s : G → ℕ)
    (x : N → ℂ) (alpha : N → G → ℂ)
    (V : Matrix (Index s 1) N ℂ)
    (hV : V*evaluation s 1 x alpha=1)
    (F : Matrix (Output s) (Index s 1) ℂ)
    (hF : ∀ o k,F o (rowIndex s 1 k)=if o=k then 1 else 0) :
    ∃ Y : Matrix N (Output s ⊕ Input s) ℂ,
      ∃ L : Matrix (Output s ⊕ Input s) N ℂ,
        (F*V)*Y=0 ∧ L*Y=1 := by
  classical
  let E := evaluation s 1 x alpha
  let U := E.submatrix id (leftFree s)
  let T := E.submatrix id (rowIndex s 1)
  let C := F.submatrix id (leftFree s)
  let L := V.submatrix (leftFree s) id
  have hT : (F*V)*T=1 := by
    change (F*V)*E.submatrix id (rowIndex s 1)=1
    rw [free_select_columns s x alpha V hV F]
    ext o k
    rw [Matrix.one_apply]
    exact hF o k
  have hU : (F*V)*U=C :=
    free_select_columns s x alpha V hV F (leftFree s)
  have hLU : L*U=1 :=
    select_same E V hV (leftFree s) (leftFree_injective s)
  have hLT : L*T=0 :=
    select_disjoint E V hV (leftFree s) (rowIndex s 1)
      (fun a b => (leftFree_disjoint s b a).symm)
  refine ⟨U-T*C,L,?_,?_⟩
  · rw [Matrix.mul_sub,← Matrix.mul_assoc (F*V),hT,hU,Matrix.one_mul,sub_self]
  · rw [Matrix.mul_sub,← Matrix.mul_assoc L,hLT,hLU,Matrix.zero_mul,sub_zero]

end FreeFactors

section Moments
variable {N O U V : Type} [Fintype N] [Fintype O]
  [DecidableEq N] [DecidableEq O]

omit [Fintype O] [DecidableEq N] [DecidableEq O] in
theorem stack_mul_zero (A : Matrix U N ℂ) (B : Matrix V N ℂ)
    (M : Matrix N O ℂ) (ha : A*M=0) (hb : B*M=0) :
    FiniteDeformation.stack A B*M=0 := by
  ext i j
  cases i with
  | inl u =>
    change (A*M) u j=0
    rw [ha,Matrix.zero_apply]
  | inr v =>
    change (B*M) v j=0
    rw [hb,Matrix.zero_apply]

variable {G H : Type} [Fintype G] [Fintype H]
  [DecidableEq G] [DecidableEq H]

omit [Fintype H] [DecidableEq H] in
/-- Combine the two actual right moment equations as the original
right stack, preserving the shared node tuple. -/
theorem right_stack_eq (t : H → ℕ) (y : O → ℂ) (beta : O → H → ℂ) :
    RightStackedRank.rightStack t y beta =
      FiniteDeformation.stack (columns t 0 y beta).transpose
        ((columns t 0 y beta).transpose*diagonal y) := by
  ext i j
  cases i with
  | inl a => exact RightStackedRank.stack_first t y beta a j
  | inr a =>
    rw [RightStackedRank.stack_second]
    change columns t 0 y beta j a*y j =
      ((columns t 0 y beta).transpose*diagonal y) a j
    rw [Matrix.mul_diagonal]
    rfl

omit [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H] in
/-- The four literal single-moment equations imply exactly the two
stacked equations used in the previously verified residual chart. -/
theorem moment_to_stacks (s : G → ℕ) (t : H → ℕ)
    (x : N → ℂ) (y : O → ℂ) (beta : O → H → ℂ)
    (W : Matrix (Index s 1) N ℂ) (M : Matrix N O ℂ)
    (hL0 : projection s 1 W*M=0)
    (hL1 : projection s 1 W*diagonal x*M=0)
    (hR0 : M*columns t 0 y beta=0)
    (hR1 : M*diagonal y*columns t 0 y beta=0) :
    LeftStackedRank.leftStack s x W*M=0 ∧
      RightStackedRank.rightStack t y beta*M.transpose=0 := by
  constructor
  · exact stack_mul_zero _ _ _ hL0 hL1
  · rw [right_stack_eq]
    apply stack_mul_zero
    · simpa only [Matrix.transpose_mul,Matrix.transpose_zero] using
        congrArg (fun A : Matrix N (Input t) ℂ => A.transpose) hR0
    · simpa only [Matrix.transpose_mul,Matrix.diagonal_transpose,
        Matrix.transpose_zero,← Matrix.mul_assoc] using
        congrArg (fun A : Matrix N (Input t) ℂ => A.transpose) hR1

end Moments

section FullStackFactors
open Module
variable {G : Type} [Fintype G] [DecidableEq G]

/-- The actual factor basis for a free projection with full stacked
rank. Unlike the one-pole complementary-column construction, this
does not constrain the two free coefficients of a zero-length path.
The factors form a basis of the kernel of the genuine projection. -/
theorem full_stack_left_factors (s : G → ℕ)
    (x : Index s 1 → ℂ)
    (P : Matrix (Output s) (Index s 1) ℂ)
    (hr : (FiniteDeformation.stack P (P*diagonal x)).rank=
      2*Fintype.card (Output s)) :
    ∃ Y : Matrix (Index s 1) (Output s ⊕ Input s) ℂ,
      ∃ L : Matrix (Output s ⊕ Input s) (Index s 1) ℂ,
        P*Y=0 ∧ L*Y=1 := by
  classical
  let S := FiniteDeformation.stack P (P*diagonal x)
  have hS : Function.Surjective S.mulVec := by
    change Function.Surjective S.mulVecLin
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    change S.rank=finrank ℂ (Output s ⊕ Output s → ℂ)
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_sum]
    exact hr.trans (two_mul _)
  have hP : Function.Surjective P.mulVec := by
    intro v
    obtain ⟨w,hw⟩ := hS (Sum.elim v (fun _ : Output s => 0))
    refine ⟨w,?_⟩
    funext i
    exact congrFun hw (.inl i)
  let K := LinearMap.ker P.mulVecLin
  have hdim := P.mulVecLin.finrank_range_add_finrank_ker
  have htop : LinearMap.range P.mulVecLin=⊤ := LinearMap.range_eq_top.mpr hP
  rw [htop,finrank_top,Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card,LeftKernel.left_cardinality] at hdim
  have hk : finrank ℂ K=Fintype.card (Output s ⊕ Input s) := by
    change finrank ℂ (LinearMap.ker P.mulVecLin)=_
    rw [Fintype.card_sum]
    omega
  let e : Fin (finrank ℂ K) ≃ (Output s ⊕ Input s) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,hk])
  let b : Basis (Output s ⊕ Input s) ℂ K := (Module.finBasis ℂ K).reindex e
  let f : (Output s ⊕ Input s → ℂ) →ₗ[ℂ] (Index s 1 → ℂ) :=
    K.subtype.comp b.equivFun.symm.toLinearMap
  let Y := LinearMap.toMatrix' f
  have hY : Function.Injective Y.mulVec := by
    intro v w hw
    rw [show Y=LinearMap.toMatrix' f from rfl,LinearMap.toMatrix'_mulVec,
      LinearMap.toMatrix'_mulVec] at hw
    apply b.equivFun.symm.injective
    apply Subtype.ext
    exact hw
  have hzero : P.mulVecLin.comp f=0 := by
    apply LinearMap.ext
    intro v
    change P.mulVecLin (b.equivFun.symm v).val=0
    exact LinearMap.mem_ker.mp (b.equivFun.symm v).property
  have hPY : P*Y=0 := by
    have hPmat : LinearMap.toMatrix' P.mulVecLin=P := by
      rw [← Matrix.toLin'_apply',LinearMap.toMatrix'_toLin']
    calc
      P*Y = LinearMap.toMatrix' P.mulVecLin*LinearMap.toMatrix' f := by
        rw [hPmat]
      _ = LinearMap.toMatrix' (P.mulVecLin.comp f) :=
        (LinearMap.toMatrix'_comp _ _).symm
      _ = 0 := by rw [hzero,map_zero]
  obtain ⟨R,hR⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp
    (FiniteDeformation.transpose_surjective Y hY)
  refine ⟨Y,R.transpose,hPY,?_⟩
  simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_one] using
    congrArg (fun M : Matrix (Output s ⊕ Input s) (Output s ⊕ Input s) ℂ =>
      M.transpose) hR

end FullStackFactors

#print axioms full_stack_left_factors
#print axioms free_select_columns
#print axioms free_left_factors
#print axioms select_product
#print axioms select_same
#print axioms select_disjoint
#print axioms leftFree_injective
#print axioms rightFree_injective
#print axioms leftFree_disjoint
#print axioms rightFree_disjoint
#print axioms left_factors
#print axioms right_factors
#print axioms stack_mul_zero
#print axioms right_stack_eq
#print axioms moment_to_stacks
end ResearchVerification.Friedland.RectH2.ChartFactorBases
