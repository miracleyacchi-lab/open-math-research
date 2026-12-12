import ResearchVerification.Friedland.RectH2.WeightedMoments
import ResearchVerification.Friedland.RectH2.FiniteDeformation

/-! RECT-H2 original proof 206ad431 §3.1: actual right weighted chart.
The right exponent range is -1,...,3t-1. The two stacks select
exponents 3j and 3j+1; their complement selects 3j-1.
This proves the full right stacked rank and identifies its actual
kernel with the transpose of the selected inverse rows. -/
namespace ResearchVerification.Friedland.RectH2.RightStackedRank

open Matrix Module WeightedMoments
open scoped BigOperators
variable {G N : Type}

def pairIndex (s : G → ℕ) : Input s ⊕ Input s → Index s 0 :=
  Sum.elim (colIndex s 0) (oneIndex s 0)

theorem pair_injective (s : G → ℕ) : Function.Injective (pairIndex s) := by
  rintro (a|a) (b|b) h
  · congr 1
    rcases a with ⟨g,i⟩
    rcases b with ⟨h',j⟩
    have hg : g=h' := congrArg Sigma.fst h
    subst h'
    have hi : 3*i.val+1=3*j.val+1 :=
      congrArg (fun q : Index s 0 => q.2.val) h
    have hj : i=j := Fin.ext (by omega)
    subst j
    rfl
  · have hi : 3*a.2.val+1=3*b.2.val+2 :=
      congrArg (fun q : Index s 0 => q.2.val) h
    omega
  · have hi : 3*a.2.val+2=3*b.2.val+1 :=
      congrArg (fun q : Index s 0 => q.2.val) h
    omega
  · congr 1
    rcases a with ⟨g,i⟩
    rcases b with ⟨h',j⟩
    have hg : g=h' := congrArg Sigma.fst h
    subst h'
    have hi : 3*i.val+2=3*j.val+2 :=
      congrArg (fun q : Index s 0 => q.2.val) h
    have hj : i=j := Fin.ext (by omega)
    subst j
    rfl

theorem row_ne_pair (s : G → ℕ) (o : Output s) (i : Input s ⊕ Input s) :
    rowIndex s 0 o ≠ pairIndex s i := by
  cases i with
  | inl i => exact row_ne_col s 0 o i
  | inr i => exact row_ne_one s 0 o i

noncomputable def pairedColumns (s : G → ℕ) (x : N → ℂ)
    (alpha : N → G → ℂ) : Matrix N (Input s ⊕ Input s) ℂ :=
  (evaluation s 0 x alpha).submatrix id (pairIndex s)

noncomputable def rightStack (s : G → ℕ) (x : N → ℂ)
    (alpha : N → G → ℂ) : Matrix (Input s ⊕ Input s) N ℂ :=
  (pairedColumns s x alpha).transpose

theorem stack_first (s : G → ℕ) (x : N → ℂ)
    (alpha : N → G → ℂ) (i : Input s) (n : N) :
    rightStack s x alpha (.inl i) n=columns s 0 x alpha n i := rfl

theorem stack_second (s : G → ℕ) (x : N → ℂ)
    (alpha : N → G → ℂ) (i : Input s) (n : N) :
    rightStack s x alpha (.inr i) n=columns s 0 x alpha n i*x n := by
  change evaluation s 0 x alpha n (oneIndex s 0 i)=
    evaluation s 0 x alpha n (colIndex s 0 i)*x n
  rw [mul_comm]
  exact (eval_one s 0 x alpha n i).symm

section Rank
variable [Fintype N] [Fintype G] [DecidableEq G]

omit [Fintype G] in
/-- Selected rows of the SAME inverse recover selected columns. -/
theorem selected_inverse {A : Type} [DecidableEq A]
    (s : G → ℕ) (x : N → ℂ) (alpha : N → G → ℂ)
    (V : Matrix (Index s 0) N ℂ) (hV : V*evaluation s 0 x alpha=1)
    (e : A → Index s 0) (he : Function.Injective e) :
    V.submatrix e id * (evaluation s 0 x alpha).submatrix id e=1 := by
  ext i j
  change (V*evaluation s 0 x alpha) (e i) (e j)=_
  rw [hV,Matrix.one_apply,Matrix.one_apply]
  simp only [he.eq_iff]

/-- The two actual stacks have full row rank. -/
theorem stacked_full_rank (s : G → ℕ) (x : N → ℂ)
    (alpha : N → G → ℂ) (V : Matrix (Index s 0) N ℂ)
    (hV : V*evaluation s 0 x alpha=1) :
    (rightStack s x alpha).rank=2*Fintype.card (Input s) := by
  classical
  have hleft := selected_inverse s x alpha V hV (pairIndex s) (pair_injective s)
  have hleft' : V.submatrix (pairIndex s) id * pairedColumns s x alpha=1 := hleft
  have hinj : Function.Injective (pairedColumns s x alpha).mulVec := by
    intro v w hv
    have H := congrArg (fun y : N → ℂ => (V.submatrix (pairIndex s) id).mulVec y) hv
    simpa only [Matrix.mulVec_mulVec,hleft',Matrix.one_mulVec] using H
  unfold rightStack
  rw [Matrix.rank_transpose]
  change finrank ℂ (LinearMap.range (pairedColumns s x alpha).mulVecLin)=_
  rw [LinearMap.finrank_range_of_inj hinj,Module.finrank_fintype_fun_eq_card,Fintype.card_sum]
  omega

omit [Fintype G] in
/-- The proposed right kernel basis consists of actual inverse rows,
and is annihilated by both original stacks. -/
theorem annihilates_basis (s : G → ℕ) (x : N → ℂ)
    (alpha : N → G → ℂ) (V : Matrix (Index s 0) N ℂ)
    (hV : V*evaluation s 0 x alpha=1) :
    rightStack s x alpha * (projection s 0 V).transpose=0 := by
  have H : projection s 0 V * pairedColumns s x alpha=0 := by
    ext o i
    change (V*evaluation s 0 x alpha) (rowIndex s 0 o) (pairIndex s i)=0
    rw [hV,Matrix.one_apply,if_neg (row_ne_pair s o i)]
  have H' := congrArg (fun M : Matrix (Output s) (Input s ⊕ Input s) ℂ => M.transpose) H
  simpa only [Matrix.transpose_mul,Matrix.transpose_zero,rightStack] using H'

theorem basis_injective (s : G → ℕ) (x : N → ℂ)
    (alpha : N → G → ℂ) (V : Matrix (Index s 0) N ℂ)
    (hV : V*evaluation s 0 x alpha=1) :
    Function.Injective (projection s 0 V).transpose.mulVec := by
  classical
  let E := (evaluation s 0 x alpha).submatrix id (rowIndex s 0)
  have H : projection s 0 V * E=1 :=
    selected_inverse s x alpha V hV (rowIndex s 0) (row_injective s 0)
  have H' : E.transpose*(projection s 0 V).transpose=1 := by
    simpa only [Matrix.transpose_mul,Matrix.transpose_one] using
      congrArg (fun M : Matrix (Output s) (Output s) ℂ => M.transpose) H
  intro v w hv
  have he := congrArg (fun y : N → ℂ => E.transpose.mulVec y) hv
  simpa only [Matrix.mulVec_mulVec,H',Matrix.one_mulVec] using he

omit [DecidableEq G] in
theorem chart_cardinality (s : G → ℕ) :
    Fintype.card (Index s 0)=2*Fintype.card (Input s)+Fintype.card (Output s) := by
  simp only [Index,Input,Output,Fintype.card_sigma,Fintype.card_fin,add_zero]
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro g _
  omega

/-- On the actual right chart, the full kernel is precisely the range
of the selected inverse columns, not merely a subspace of it. -/
theorem exact_right_kernel (s : G → ℕ) (x : N → ℂ)
    (alpha : N → G → ℂ) (V : Matrix (Index s 0) N ℂ)
    (e : N ≃ Index s 0) (hV : V*evaluation s 0 x alpha=1) :
    LinearMap.ker (rightStack s x alpha).mulVecLin =
      LinearMap.range (projection s 0 V).transpose.mulVecLin := by
  classical
  let A := (rightStack s x alpha).mulVecLin
  let B := (projection s 0 V).transpose.mulVecLin
  have hz : LinearMap.range B ≤ LinearMap.ker A := by
    rintro _ ⟨v,rfl⟩
    apply LinearMap.mem_ker.mpr
    change (rightStack s x alpha).mulVec ((projection s 0 V).transpose.mulVec v)=0
    rw [Matrix.mulVec_mulVec,annihilates_basis s x alpha V hV,Matrix.zero_mulVec]
  have hB : finrank ℂ (LinearMap.range B)=Fintype.card (Output s) := by
    have hi : Function.Injective B := basis_injective s x alpha V hV
    rw [LinearMap.finrank_range_of_inj hi,Module.finrank_fintype_fun_eq_card]
  have hA : finrank ℂ (LinearMap.range A)=2*Fintype.card (Input s) :=
    stacked_full_rank s x alpha V hV
  have H := A.finrank_range_add_finrank_ker
  rw [hA,Module.finrank_fintype_fun_eq_card,Fintype.card_congr e,chart_cardinality s] at H
  have he : finrank ℂ (LinearMap.ker A)=finrank ℂ (LinearMap.range B) := by
    omega
  exact (Submodule.eq_of_le_of_finrank_eq hz he.symm).symm

end Rank

#print axioms pair_injective
#print axioms selected_inverse
#print axioms stacked_full_rank
#print axioms annihilates_basis
#print axioms exact_right_kernel
end ResearchVerification.Friedland.RectH2.RightStackedRank
