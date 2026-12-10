import ResearchVerification.Friedland.RankPivotSelection

/-! Select the actual deficient-row relation in the simultaneous
radial incidence proof. The relation uses a genuine basis of rows,
and its coefficient at an omitted row is 1. The minimum contraction
rank hypothesis therefore gives a nonzero square pivot on the other
long factor. No assertion of independence of the radial equations
is made. -/

namespace ResearchVerification.Friedland.MultiRadialSelection

open Matrix
open scoped BigOperators

variable {J C : Type} {d : ℕ}

noncomputable def rows [Fintype J]
    (F : Fin d → J → C → ℂ) (y : J → ℂ) :
    Matrix (Fin d) C ℂ :=
  fun l b => ∑ a,F l a b*y a

noncomputable def combination (F : Fin d → J → C → ℂ) (alpha : Fin d → ℂ) :
    Matrix C J ℂ :=
  fun b a => ∑ l,alpha l*F l a b

noncomputable def missingMatrix {j : ℕ}
    (F : Fin d → J → C → ℂ) (e : Fin j ↪ Fin d) (k : Fin d)
    (lambda : Fin j → ℂ) : Matrix C J ℂ :=
  fun b a => F k a b-∑ i,lambda i*F (e i) a b

def Minrank [Fintype J] (F : Fin d → J → C → ℂ) : Prop :=
  ∀ alpha : Fin d → ℂ,alpha ≠ 0 → d ≤ (combination F alpha).rank

/-- When the row rank is deficient, choose one actual omitted row
and its actual coefficients in the selected row basis. -/
theorem omitted_row [Fintype C] (R : Matrix (Fin d) C ℂ)
    (hR : R.rank<d) :
    ∃ (e : Fin R.rank ↪ Fin d) (k : Fin d) (lambda : Fin R.rank → ℂ),
      k ∉ Set.range e ∧ ∀ b,R k b=∑ i,lambda i*R (e i) b := by
  classical
  obtain ⟨e,U,V,hfac,_,hV⟩ := RowRankCharts.row_factor R
  have hmissing : ∃ k : Fin d,k ∉ Set.range e := by
    by_contra! H
    have he : Function.Surjective e := fun k => H k
    have hc := Fintype.card_congr (Equiv.ofBijective e ⟨e.injective,he⟩)
    simp only [Fintype.card_fin] at hc
    omega
  obtain ⟨k,hk⟩ := hmissing
  refine ⟨e,k,U k,hk,?_⟩
  intro b
  simpa only [hV] using hfac k b

noncomputable def missingCoeff {j : ℕ}
    (e : Fin j ↪ Fin d) (k : Fin d) (lambda : Fin j → ℂ) :
    Fin d → ℂ :=
  fun l => (if l=k then 1 else 0)-∑ i,if e i=l then lambda i else 0

/-- The chosen coefficient vector is nonzero for the actual relation,
including the empty basis when the row matrix has rank zero. -/
theorem missingCoeff_nonzero {j : ℕ}
    (e : Fin j ↪ Fin d) (k : Fin d) (lambda : Fin j → ℂ)
    (hk : k ∉ Set.range e) :
    missingCoeff e k lambda ≠ 0 := by
  classical
  have hsum : (∑ i : Fin j,if e i=k then lambda i else 0)=0 := by
    apply Finset.sum_eq_zero
    intro i _
    exact if_neg (fun h => hk ⟨i,h⟩)
  have he : missingCoeff e k lambda k=1 := by
    simp [missingCoeff,hsum]
  intro h
  rw [h] at he
  exact zero_ne_one he

/-- This is the genuine contraction corresponding to the omitted
row. In particular the minrank hypothesis applies to it. -/
theorem missingMatrix_eq {j : ℕ}
    (F : Fin d → J → C → ℂ) (e : Fin j ↪ Fin d) (k : Fin d)
    (lambda : Fin j → ℂ) :
    missingMatrix F e k lambda=combination F (missingCoeff e k lambda) := by
  classical
  ext b a
  unfold missingMatrix combination missingCoeff
  simp only [sub_mul,Finset.sum_sub_distrib,Finset.sum_mul]
  have h₁ : (∑ l : Fin d,(if l=k then 1 else 0)*F l a b)=F k a b := by
    simp [ite_mul]
  rw [h₁]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [ite_mul,eq_comm]

/-- The omitted-row relation forces y into the kernel of this
actual nonzero coefficient combination. -/
theorem missing_kernel [Fintype J] {j : ℕ}
    (F : Fin d → J → C → ℂ) (y : J → ℂ)
    (e : Fin j ↪ Fin d) (k : Fin d) (lambda : Fin j → ℂ)
    (h : ∀ b,rows F y k b=∑ i,lambda i*rows F y (e i) b) :
    (missingMatrix F e k lambda).mulVec y=0 := by
  funext b
  change (∑ a,(F k a b-∑ i,lambda i*F (e i) a b)*y a)=0
  have h₁ : (∑ a,(∑ i,lambda i*F (e i) a b)*y a)=
      ∑ i,lambda i*rows F y (e i) b := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    unfold rows
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [show (∑ a,(F k a b-∑ i,lambda i*F (e i) a b)*y a)=
    (∑ a,F k a b*y a)-(∑ a,(∑ i,lambda i*F (e i) a b)*y a) by
      simp only [sub_mul,Finset.sum_sub_distrib],h₁]
  change rows F y k b-(∑ i,lambda i*rows F y (e i) b)=0
  rw [h,sub_self]

/-- The full row-rank branch needs only a pivot of size d in z. -/
theorem full_branch [Fintype J] [Fintype C]
    (F : Fin d → J → C → ℂ) (y : J → ℂ) (z : C → ℂ)
    (hy : (rows F y).rank=d) (hz : (rows F y).mulVec z=0) :
    ∃ (r : Fin d ↪ Fin d) (e : Fin d ↪ C),
      ((rows F y).submatrix r e).det ≠ 0 ∧ (rows F y).mulVec z=0 := by
  obtain ⟨r,e,h⟩ := RankPivotSelection.exists_minor (rows F y) d (by rw [hy])
  exact ⟨r,e,h,hz⟩

/-- The rank-deficient branch supplies two actual pivots, of sizes
d for y and j for z, and j genuine coefficients. -/
theorem deficient_branch [Fintype J] [Fintype C]
    (F : Fin d → J → C → ℂ) (hmin : Minrank F)
    (y : J → ℂ) (z : C → ℂ) (hdef : (rows F y).rank<d)
    (hz : (rows F y).mulVec z=0) :
    let j := (rows F y).rank
    ∃ (e : Fin j ↪ Fin d) (k : Fin d) (lambda : Fin j → ℂ)
      (rY : Fin d ↪ C) (eY : Fin d ↪ J)
      (rZ : Fin j ↪ Fin d) (eZ : Fin j ↪ C),
      k ∉ Set.range e ∧
      (missingMatrix F e k lambda).mulVec y=0 ∧
      ((missingMatrix F e k lambda).submatrix rY eY).det ≠ 0 ∧
      (rows F y).mulVec z=0 ∧
      ((rows F y).submatrix rZ eZ).det ≠ 0 := by
  dsimp only
  obtain ⟨e,k,lambda,hk,hr⟩ := omitted_row (rows F y) hdef
  have hRank : d ≤ (missingMatrix F e k lambda).rank := by
    rw [missingMatrix_eq]
    exact hmin _ (missingCoeff_nonzero e k lambda hk)
  obtain ⟨rY,eY,hY⟩ := RankPivotSelection.exists_minor
    (missingMatrix F e k lambda) d hRank
  obtain ⟨rZ,eZ,hZ⟩ := RankPivotSelection.exists_minor
    (rows F y) (rows F y).rank le_rfl
  exact ⟨e,k,lambda,rY,eY,rZ,eZ,hk,
    missing_kernel F y e k lambda hr,hY,hz,hZ⟩

/-- Parameter count in the two-pivot branch. The new relation
coefficients exactly compensate for the smaller z pivot. -/
theorem parameter_budget (N m n d j : ℕ) (_hjm : j ≤ d)
    (hdm : d ≤ m) (hjn : j ≤ n) :
    N+j+(m-d)+(n-j)=N+m+n-d := by omega

#print axioms omitted_row
#print axioms missingMatrix_eq
#print axioms missing_kernel
#print axioms deficient_branch
#print axioms parameter_budget

end ResearchVerification.Friedland.MultiRadialSelection
