import ResearchVerification.Friedland.RectH2.LeftStackedRank

/-! RECT-H2, 206ad431 §3.1: exact left kernel after proving the
actual stacked full rank. The kernel basis is the original selected
evaluation columns, not an abstract arbitrary basis. -/
namespace ResearchVerification.Friedland.RectH2.LeftKernel

open Matrix Module WeightedMoments LeftStackedRank
open scoped BigOperators
variable {G N : Type}

theorem col_injective (s : G → ℕ) (extra : ℕ) :
    Function.Injective (colIndex s extra) := by
  rintro ⟨g,a⟩ ⟨h,b⟩ he
  have hg : g=h := congrArg Sigma.fst he
  subst h
  have hn : 3*a.val+1=3*b.val+1 :=
    congrArg (fun q : Index s extra => q.2.val) he
  have hab : a=b := Fin.ext (by omega)
  subst b
  rfl

section
variable [Fintype N] [DecidableEq G]

/-- The actual selected columns have a left inverse. -/
theorem columns_left_inverse (s : G → ℕ) (extra : ℕ)
    (x : N → ℂ) (alpha : N → G → ℂ)
    (V : Matrix (Index s extra) N ℂ)
    (hV : V*evaluation s extra x alpha=1) :
    V.submatrix (colIndex s extra) id * columns s extra x alpha=1 := by
  ext i j
  change (V*evaluation s extra x alpha) (colIndex s extra i) (colIndex s extra j)=_
  rw [hV,Matrix.one_apply,Matrix.one_apply]
  simp only [(col_injective s extra).eq_iff]

end

section
variable [Fintype N] [Fintype G] [DecidableEq G]

theorem columns_injective (s : G → ℕ) (extra : ℕ)
    (x : N → ℂ) (alpha : N → G → ℂ)
    (V : Matrix (Index s extra) N ℂ)
    (hV : V*evaluation s extra x alpha=1) :
    Function.Injective (columns s extra x alpha).mulVec := by
  intro v w hv
  have H := congrArg (fun y : N → ℂ => (V.submatrix (colIndex s extra) id).mulVec y) hv
  simpa only [Matrix.mulVec_mulVec,columns_left_inverse s extra x alpha V hV,
    Matrix.one_mulVec] using H

end

section
variable [Fintype N] [DecidableEq N] [DecidableEq G]

/-- The same columns vanish under both of the genuine stacked maps. -/
theorem annihilates_columns (s : G → ℕ) (x : N → ℂ)
    (alpha : N → G → ℂ) (V : Matrix (Index s 1) N ℂ)
    (hV : V*evaluation s 1 x alpha=1) :
    leftStack s x V*columns s 1 x alpha=0 := by
  ext o j
  cases o with
  | inl o =>
    change (projection s 1 V*columns s 1 x alpha) o j=0
    rw [moment_zero s 1 x alpha V hV]
    rfl
  | inr o =>
    change (projection s 1 V*diagonal x*columns s 1 x alpha) o j=0
    rw [moment_one s 1 x alpha V hV]
    rfl

end

theorem left_cardinality [Fintype G] (s : G → ℕ) :
    Fintype.card (Index s 1)=2*Fintype.card (Output s)+Fintype.card (Input s) := by
  simp only [Index,Input,Output,Fintype.card_sigma,Fintype.card_fin]
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro g _
  omega

section
variable [Fintype N] [Fintype G] [DecidableEq G] [DecidableEq N]

/-- Exact equality on the original disjoint-support left chart.
The two vanishings and independence are valid on all invertible
charts; the rank witness supplies equality at this specialization. -/
theorem exact_left_kernel (s : G → ℕ) (e : N ≃ Index s 1)
    (x : N → ℂ) (hnz : ∀ n,x n≠0) (V : Matrix (Index s 1) N ℂ)
    (hV : V*evaluation s 1 x (EvaluationChart.supportWeights s 1 e)=1) :
    LinearMap.ker (leftStack s x V).mulVecLin =
      LinearMap.range (columns s 1 x (EvaluationChart.supportWeights s 1 e)).mulVecLin := by
  classical
  let alpha := EvaluationChart.supportWeights s 1 e
  let A := (leftStack s x V).mulVecLin
  let B := (columns s 1 x alpha).mulVecLin
  have hsub : LinearMap.range B ≤ LinearMap.ker A := by
    rintro _ ⟨v,rfl⟩
    apply LinearMap.mem_ker.mpr
    change (leftStack s x V).mulVec ((columns s 1 x alpha).mulVec v)=0
    rw [Matrix.mulVec_mulVec,annihilates_columns s x alpha V hV,Matrix.zero_mulVec]
  have hA : finrank ℂ (LinearMap.range A)=2*Fintype.card (Output s) :=
    left_stack_full_rank s e x hnz V hV
  have hB : finrank ℂ (LinearMap.range B)=Fintype.card (Input s) := by
    have hi : Function.Injective B := columns_injective s 1 x alpha V hV
    rw [LinearMap.finrank_range_of_inj hi,Module.finrank_fintype_fun_eq_card]
  have H := A.finrank_range_add_finrank_ker
  rw [hA,Module.finrank_fintype_fun_eq_card,Fintype.card_congr e,left_cardinality] at H
  exact (Submodule.eq_of_le_of_finrank_eq hsub (by omega)).symm

end

#print axioms columns_left_inverse
#print axioms columns_injective
#print axioms annihilates_columns
#print axioms left_cardinality
#print axioms exact_left_kernel
end ResearchVerification.Friedland.RectH2.LeftKernel
