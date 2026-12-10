import ResearchVerification.Friedland.RowRankCharts
import ResearchVerification.Friedland.KernelPivotChart

/-! Selection of actual nonsingular minors for the multi-equation
radial charts. Use the existing genuine row factorization twice
and restrict a surjective row map. All pivots are selected from
the original matrix, including rank zero and empty minors. -/

namespace ResearchVerification.Friedland.RankPivotSelection

open Matrix Module
open scoped BigOperators

/-- The genuine row factorization gives a row submatrix of full rank. -/
theorem row_basis {I J : Type} [Fintype I] [Fintype J]
    (A : Matrix I J ℂ) :
    ∃ e : Fin A.rank ↪ I,(A.submatrix e id).rank=A.rank := by
  classical
  obtain ⟨e,U,V,hfac,_,hV⟩ := RowRankCharts.row_factor A
  let C : Matrix I (Fin A.rank) ℂ := U
  let B : Matrix (Fin A.rank) J ℂ := V
  have hB : B=A.submatrix e id := by
    ext i j
    exact hV i j
  have hA : A=C*B := by
    ext i j
    exact hfac i j
  refine ⟨e,?_⟩
  apply le_antisymm (Matrix.rank_submatrix_le A e id)
  calc
    A.rank=(C*B).rank := congrArg Matrix.rank hA
    _ ≤ B.rank := Matrix.rank_mul_le_right C B
    _ = _ := congrArg Matrix.rank hB

/-- Full row rank is surjectivity on the actual coordinate space. -/
theorem surj_of_full_rows {J : Type} [Fintype J] {k : ℕ}
    (B : Matrix (Fin k) J ℂ) (hb : B.rank=k) :
    Function.Surjective B.mulVec := by
  classical
  change Function.Surjective B.mulVecLin
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  change B.rank=Module.finrank ℂ (Fin k → ℂ)
  rw [hb,Module.finrank_pi,Fintype.card_fin]

theorem full_rows_of_surj {J : Type} [Fintype J] {k : ℕ}
    (B : Matrix (Fin k) J ℂ) (hb : Function.Surjective B.mulVec) :
    B.rank=k := by
  classical
  change Function.Surjective B.mulVecLin at hb
  change Module.finrank ℂ (LinearMap.range B.mulVecLin)=k
  rw [LinearMap.range_eq_top.mpr hb,finrank_top,Module.finrank_pi,Fintype.card_fin]

/-- Restricting any onto row map to a subset of its output coordinates
is again onto: extend the target by zero, not by assuming an
independence condition for new variables. -/
theorem restrict_rows {I J K : Type} [Fintype J]
    (B : Matrix I J ℂ) (hb : Function.Surjective B.mulVec)
    (e : K ↪ I) :
    Function.Surjective (B.submatrix e id).mulVec := by
  classical
  intro v
  let w := Function.extend e v (fun _ => 0)
  obtain ⟨u,hu⟩ := hb w
  refine ⟨u,?_⟩
  funext i
  have H := congrFun hu (e i)
  change B.mulVec u (e i)=w (e i) at H
  change B.mulVec u (e i)=v i
  rw [H]
  exact e.injective.extend_apply v (fun _ => 0) i

/-- Every rank lower bound supplies a genuine square minor of that
size in the original matrix. The embeddings include the ordering
of the actual selected rows and columns. -/
theorem exists_minor {I J : Type} [Fintype I] [Fintype J]
    (A : Matrix I J ℂ) (k : ℕ) (hk : k ≤ A.rank) :
    ∃ r : Fin k ↪ I,∃ e : Fin k ↪ J,(A.submatrix r e).det ≠ 0 := by
  classical
  obtain ⟨r₀,hr₀⟩ := row_basis A
  let p : Fin k ↪ Fin A.rank :=
    ⟨Fin.castLE hk,fun i j H => Fin.ext
      (congrArg (fun x : Fin A.rank => x.val) H)⟩
  let r : Fin k ↪ I := ⟨fun i => r₀ (p i),r₀.injective.comp p.injective⟩
  let B := A.submatrix r₀ id
  let M : Matrix (Fin k) J ℂ := A.submatrix r id
  have hB : Function.Surjective B.mulVec := surj_of_full_rows B hr₀
  have hM : Function.Surjective M.mulVec := by
    change Function.Surjective (B.submatrix p id).mulVec
    exact restrict_rows B hB p
  have hMr : M.rank=k := full_rows_of_surj M hM
  have ht : M.transpose.rank=k := (Matrix.rank_transpose M).trans hMr
  obtain ⟨c₀,hc₀⟩ := row_basis M.transpose
  let q : Fin k ≃ Fin M.transpose.rank := finCongr ht.symm
  let c : Fin k ↪ J := ⟨fun i => c₀ (q i),c₀.injective.comp q.injective⟩
  let D : Matrix (Fin k) (Fin k) ℂ := M.transpose.submatrix c id
  have hD : D.rank=k := by
    have hEq : D=(M.transpose.submatrix c₀ id).submatrix q (Equiv.refl (Fin k)) := by
      ext i j
      rfl
    rw [hEq,Matrix.rank_submatrix,hc₀,ht]
  have hu : IsUnit D := Matrix.mulVec_surjective_iff_isUnit.mp
    (surj_of_full_rows D hD)
  have hd : D.det ≠ 0 := isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det D).mp hu)
  refine ⟨r,c,?_⟩
  have he : A.submatrix r c=D.transpose := by
    ext i j
    rfl
  rwa [he,Matrix.det_transpose]

/-- Select and recover a pivot for every actual kernel vector on
every specialization of a polynomial family. This is the exact
one-stage input used by the sequential two-stage radial charts. -/
theorem kernel_chart_of_rank {I J P : Type} [Fintype I] [Fintype J]
    (A : I → J → MvPolynomial P ℂ) (x : P → ℂ) (v : J → ℂ)
    (hv : Matrix.mulVec (fun i j => MvPolynomial.eval x (A i j)) v=0)
    (k : ℕ) (hk : k ≤ Matrix.rank (fun i j => MvPolynomial.eval x (A i j))) :
    ∃ (r : Fin k ↪ I) (e : Fin k ↪ J)
      (h : MvPolynomial.eval (KernelPivotChart.pack e x v)
        (KernelPivotChart.den A r e) ≠ 0),
      ∀ j,RationalIncidence.specialize (KernelPivotChart.den A r e)
        (KernelPivotChart.pack e x v) h (KernelPivotChart.chart A r e j)=v j := by
  let M : Matrix I J ℂ := fun i j => MvPolynomial.eval x (A i j)
  obtain ⟨r,e,hd⟩ := exists_minor M k hk
  obtain ⟨h,hrec⟩ := KernelPivotChart.recovers A r e x v hv hd
  exact ⟨r,e,h,hrec⟩

#print axioms row_basis
#print axioms exists_minor
#print axioms kernel_chart_of_rank

end ResearchVerification.Friedland.RankPivotSelection
