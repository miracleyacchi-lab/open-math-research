import ResearchVerification.Friedland.SchurRank
import ResearchVerification.Friedland.RankPivotSelection

/-! Schur complement for an actual selected minor, with no requirement
that the pivot occupy the first coordinates. Keep the exact complement
types, and allow a rank-zero pivot. The equality is on the original
matrix, not a symbolic matrix with unrelated entries. -/

namespace ResearchVerification.Friedland.SquareH2.SelectedSchurPivot

open Matrix
open scoped BigOperators Classical

variable {I J U V : Type} {k : ℕ}

abbrev Outside {T : Type} (e : Fin k ↪ T) := KernelPivotChart.Outside e

noncomputable def split {T : Type} (e : Fin k ↪ T) :
    Fin k ⊕ Outside e ≃ T := by
  classical
  exact ((Equiv.ofInjective e e.injective).sumCongr
    (Equiv.refl (Outside e))).trans (Equiv.Set.sumCompl (Set.range e))

theorem split_inl {T : Type} (e : Fin k ↪ T) (a : Fin k) :
    split e (.inl a)=e a := rfl

theorem split_inr {T : Type} (e : Fin k ↪ T) (a : Outside e) :
    split e (.inr a)=a.val := rfl

noncomputable def splitMarked {T V : Type} (e : Fin k ↪ T) :
    Fin k ⊕ (Outside e ⊕ V) ≃ T ⊕ V :=
  (Equiv.sumAssoc (Fin k) (Outside e) V).symm.trans
    ((split e).sumCongr (Equiv.refl V))

theorem splitMarked_inl {T V : Type} (e : Fin k ↪ T) (a : Fin k) :
    splitMarked (V:=V) e (.inl a)=Sum.inl (e a) := rfl

theorem splitMarked_out {T V : Type} (e : Fin k ↪ T) (a : Outside e) :
    splitMarked (V:=V) e (.inr (.inl a))=Sum.inl a.val := rfl

theorem splitMarked_free {T V : Type} (e : Fin k ↪ T) (a : V) :
    splitMarked (V:=V) e (.inr (.inr a))=Sum.inr a := rfl

def pivot (M : Matrix I J ℂ) (r : Fin k ↪ I) (e : Fin k ↪ J) :
    Matrix (Fin k) (Fin k) ℂ := M.submatrix r e

def north (M : Matrix I J ℂ) (r : Fin k ↪ I) (e : Fin k ↪ J) :
    Matrix (Fin k) (Outside e) ℂ := M.submatrix r Subtype.val

def west (M : Matrix I J ℂ) (r : Fin k ↪ I) (e : Fin k ↪ J) :
    Matrix (Outside r) (Fin k) ℂ := M.submatrix Subtype.val e

def tail (M : Matrix I J ℂ) (r : Fin k ↪ I) (e : Fin k ↪ J) :
    Matrix (Outside r) (Outside e) ℂ := M.submatrix Subtype.val Subtype.val

noncomputable def residual (M : Matrix I J ℂ) (r : Fin k ↪ I) (e : Fin k ↪ J) :
    Matrix (Outside r) (Outside e) ℂ :=
  tail M r e-west M r e*(pivot M r e)⁻¹*north M r e

theorem block_eq (M : Matrix I J ℂ) (r : Fin k ↪ I) (e : Fin k ↪ J) :
    M.submatrix (split r) (split e)=
      fromBlocks (pivot M r e) (north M r e) (west M r e) (tail M r e) := by
  ext i j
  cases i <;> cases j <;> rfl

/-- Removing a genuine invertible minor lowers rank by its size. -/
theorem rank_eq [Fintype I] [Fintype J]
    (M : Matrix I J ℂ) (r : Fin k ↪ I) (e : Fin k ↪ J)
    (hd : (pivot M r e).det ≠ 0) :
    M.rank=k+(residual M r e).rank := by
  classical
  let A := pivot M r e
  let : Invertible A := Matrix.invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr hd)
  have H := SchurRank.schur_rank A (north M r e) (west M r e) (tail M r e)
  have Hblock : fromBlocks A (north M r e) (west M r e) (tail M r e)=
      M.submatrix (split r) (split e) := (block_eq M r e).symm
  rw [Hblock,Matrix.rank_submatrix,Matrix.invOf_eq_nonsing_inv,
    Fintype.card_fin] at H
  exact H

theorem rank_zero_eq [Fintype I] [Fintype J] (M : Matrix I J ℂ)
    (h : M.rank=0) : M=0 := by
  classical
  obtain ⟨e,A,B,hfac,_,_⟩ := RowRankCharts.row_factor M
  ext i j
  rw [hfac]
  have he : IsEmpty (Fin M.rank) := by rw [h]; infer_instance
  let _ : IsEmpty (Fin M.rank) := he
  simp

/-- A rank-size pivot determines every complementary entry. -/
theorem residual_zero [Fintype I] [Fintype J]
    (M : Matrix I J ℂ) (r : Fin k ↪ I) (e : Fin k ↪ J)
    (hd : (pivot M r e).det ≠ 0) (hr : M.rank=k) :
    residual M r e=0 := by
  apply rank_zero_eq
  have H := rank_eq M r e hd
  omega

/-- Determinant-cleared Schur complement, usable in polynomial
families without an independent matrix inverse parameter. -/
noncomputable def cleared (M : Matrix I J ℂ) (r : Fin k ↪ I)
    (e : Fin k ↪ J) : Matrix (Outside r) (Outside e) ℂ :=
  (pivot M r e).det • tail M r e-
    west M r e*(pivot M r e).adjugate*north M r e

theorem cleared_eq [Fintype I] [Fintype J]
    (M : Matrix I J ℂ) (r : Fin k ↪ I) (e : Fin k ↪ J)
    (hd : (pivot M r e).det ≠ 0) :
    cleared M r e=(pivot M r e).det • residual M r e := by
  classical
  let A := pivot M r e
  have hU : IsUnit A.det := isUnit_iff_ne_zero.mpr hd
  have hA : A.det • A⁻¹=A.adjugate := by
    calc
      _ = (A⁻¹*A)*A.adjugate := by
        rw [Matrix.mul_assoc,Matrix.mul_adjugate,Matrix.mul_smul,Matrix.mul_one]
      _ = _ := by rw [Matrix.nonsing_inv_mul A hU,Matrix.one_mul]
  change A.det • tail M r e-west M r e*A.adjugate*north M r e=
    A.det • (tail M r e-west M r e*A⁻¹*north M r e)
  rw [smul_sub,← hA,Matrix.mul_smul,Matrix.smul_mul]

theorem cleared_rank [Fintype I] [Fintype J]
    (M : Matrix I J ℂ) (r : Fin k ↪ I) (e : Fin k ↪ J)
    (hd : (pivot M r e).det ≠ 0) :
    M.rank=k+(cleared M r e).rank := by
  rw [cleared_eq M r e hd,Matrix.rank_smul_of_mem_nonZeroDivisors _
    (mem_nonZeroDivisors_of_ne_zero hd)]
  exact rank_eq M r e hd

#print axioms rank_eq
#print axioms residual_zero
#print axioms cleared_eq
#print axioms cleared_rank

end ResearchVerification.Friedland.SquareH2.SelectedSchurPivot
