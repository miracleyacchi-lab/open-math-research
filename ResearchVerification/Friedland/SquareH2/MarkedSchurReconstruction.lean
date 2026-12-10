import ResearchVerification.Friedland.SquareH2.SelectedSchurPivot
import ResearchVerification.Friedland.SquareH2.ZeroCornerCharts
import ResearchVerification.Friedland.SquareH2.MarkedBlockCharts

/-! Recover the actual complete marked/unmarked matrix after a
rank-size minor in its marked square is eliminated. Only the two
rectangles adjoining the selected pivot and the zero-corner
residual are new variables. Clear the genuine pivot determinant
rather than introducing independent inverse entries. -/

namespace ResearchVerification.Friedland.SquareH2.MarkedSchurReconstruction

open Matrix
open scoped BigOperators Classical

variable {I U : Type} {c : ℕ}

abbrev Out (e : Fin c ↪ I) := KernelPivotChart.Outside e

def marked (M : Matrix (I ⊕ U) (I ⊕ U) ℂ) : Matrix I I ℂ :=
  M.submatrix Sum.inl Sum.inl

def A (Q : Matrix I I ℂ) (r e : Fin c ↪ I) :
    Matrix (Fin c) (Fin c) ℂ := Q.submatrix r e

def B (Q : Matrix I I ℂ) (r e : Fin c ↪ I)
    (X : Matrix (Fin c) U ℂ) : Matrix (Fin c) (Out e ⊕ U) ℂ :=
  fun i j => j.elim (fun a => Q (r i) a.val) (X i)

def C (Q : Matrix I I ℂ) (r e : Fin c ↪ I)
    (Y : Matrix U (Fin c) ℂ) : Matrix (Out r ⊕ U) (Fin c) ℂ :=
  fun i j => i.elim (fun a => Q a.val (e j)) (fun a => Y a j)

def Xof (M : Matrix (I ⊕ U) (I ⊕ U) ℂ) (r : Fin c ↪ I) :
    Matrix (Fin c) U ℂ := fun i j => M (.inl (r i)) (.inr j)

def Yof (M : Matrix (I ⊕ U) (I ⊕ U) ℂ) (e : Fin c ↪ I) :
    Matrix U (Fin c) ℂ := fun i j => M (.inr i) (.inl (e j))

def Dof (M : Matrix (I ⊕ U) (I ⊕ U) ℂ) (r e : Fin c ↪ I) :
    Matrix (Out r ⊕ U) (Out e ⊕ U) ℂ :=
  M.submatrix (Sum.map Subtype.val id) (Sum.map Subtype.val id)

noncomputable def residual (M : Matrix (I ⊕ U) (I ⊕ U) ℂ)
    (r e : Fin c ↪ I) : Matrix (Out r ⊕ U) (Out e ⊕ U) ℂ :=
  Dof M r e-C (marked M) r e (Yof M e)*
    (A (marked M) r e)⁻¹*B (marked M) r e (Xof M r)

theorem reindex_eq (M : Matrix (I ⊕ U) (I ⊕ U) ℂ)
    (r e : Fin c ↪ I) :
    M.submatrix (SelectedSchurPivot.splitMarked (V:=U) r)
      (SelectedSchurPivot.splitMarked (V:=U) e)=
      fromBlocks (A (marked M) r e) (B (marked M) r e (Xof M r))
        (C (marked M) r e (Yof M e)) (Dof M r e) := by
  ext i j
  rcases i with i|i|i <;> rcases j with j|j|j <;> rfl

/-- The Schur residual keeps the exact complementary marked rows
and columns. Their marked corner is zero because the selected
minor has the rank of the entire marked square. -/
theorem residual_corner [Fintype I] [Fintype U]
    (M : Matrix (I ⊕ U) (I ⊕ U) ℂ) (r e : Fin c ↪ I)
    (hdet : (A (marked M) r e).det ≠ 0) (hrank : (marked M).rank=c) :
    ∀ i : Out r,∀ j : Out e,residual M r e (.inl i) (.inl j)=0 := by
  classical
  have H := SelectedSchurPivot.residual_zero (marked M) r e hdet hrank
  intro i j
  change marked M i.val j.val-
    (C (marked M) r e (Yof M e)*(A (marked M) r e)⁻¹*
      B (marked M) r e (Xof M r)) (.inl i) (.inl j)=0
  exact congrFun (congrFun H i) j

theorem rank_eq [Fintype I] [Fintype U]
    (M : Matrix (I ⊕ U) (I ⊕ U) ℂ) (r e : Fin c ↪ I)
    (hdet : (A (marked M) r e).det ≠ 0) :
    M.rank=c+(residual M r e).rank := by
  classical
  let P := A (marked M) r e
  let : Invertible P := Matrix.invertibleOfIsUnitDet P (isUnit_iff_ne_zero.mpr hdet)
  have H := SchurRank.schur_rank P (B (marked M) r e (Xof M r))
    (C (marked M) r e (Yof M e)) (Dof M r e)
  have he : fromBlocks P (B (marked M) r e (Xof M r))
      (C (marked M) r e (Yof M e)) (Dof M r e)=
      M.submatrix (SelectedSchurPivot.splitMarked (V:=U) r)
        (SelectedSchurPivot.splitMarked (V:=U) e) := (reindex_eq M r e).symm
  rw [he,Matrix.rank_submatrix,Fintype.card_fin,Matrix.invOf_eq_nonsing_inv] at H
  exact H

section Polynomial

open MvPolynomial
variable {P : Type}

noncomputable def liftA (Q : Matrix I I (MvPolynomial P ℂ)) (r e : Fin c ↪ I) :
    Matrix (Fin c) (Fin c) (MvPolynomial P ℂ) := Q.submatrix r e

noncomputable def liftB (Q : Matrix I I (MvPolynomial P ℂ)) (r e : Fin c ↪ I)
    (X : Matrix (Fin c) U (MvPolynomial P ℂ)) :
    Matrix (Fin c) (Out e ⊕ U) (MvPolynomial P ℂ) :=
  fun i j => j.elim (fun a => Q (r i) a.val) (X i)

noncomputable def liftC (Q : Matrix I I (MvPolynomial P ℂ)) (r e : Fin c ↪ I)
    (Y : Matrix U (Fin c) (MvPolynomial P ℂ)) :
    Matrix (Out r ⊕ U) (Fin c) (MvPolynomial P ℂ) :=
  fun i j => i.elim (fun a => Q a.val (e j)) (fun a => Y a j)

/-- Polynomial numerator for the complete matrix. At an actual
nonzero pivot specialization it is exactly det(pivot) times
the original matrix. The Schur correction is polynomial adjugate. -/
noncomputable def numerator
    (Q : Matrix I I (MvPolynomial P ℂ)) (r e : Fin c ↪ I)
    (X : Matrix (Fin c) U (MvPolynomial P ℂ))
    (Y : Matrix U (Fin c) (MvPolynomial P ℂ))
    (Z : Matrix (Out r ⊕ U) (Out e ⊕ U) (MvPolynomial P ℂ)) :
    Matrix (I ⊕ U) (I ⊕ U) (MvPolynomial P ℂ) :=
  let a := liftA Q r e
  let b := liftB Q r e X
  let d := liftC Q r e Y
  let N := a.det • fromBlocks a b d Z+
    fromBlocks 0 0 0 (d*a.adjugate*b)
  N.submatrix (SelectedSchurPivot.splitMarked (V:=U) r).symm
    (SelectedSchurPivot.splitMarked (V:=U) e).symm

theorem eval_liftA (Q : Matrix I I (MvPolynomial P ℂ)) (r e : Fin c ↪ I)
    (v : P → ℂ) :
    (liftA Q r e).map (eval v)=A (Q.map (eval v)) r e := rfl

theorem eval_liftB (Q : Matrix I I (MvPolynomial P ℂ)) (r e : Fin c ↪ I)
    (X : Matrix (Fin c) U (MvPolynomial P ℂ)) (v : P → ℂ) :
    (liftB Q r e X).map (eval v)=B (Q.map (eval v)) r e (X.map (eval v)) := by
  ext i j
  cases j <;> rfl

theorem eval_liftC (Q : Matrix I I (MvPolynomial P ℂ)) (r e : Fin c ↪ I)
    (Y : Matrix U (Fin c) (MvPolynomial P ℂ)) (v : P → ℂ) :
    (liftC Q r e Y).map (eval v)=C (Q.map (eval v)) r e (Y.map (eval v)) := by
  ext i j
  cases i <;> rfl

/-- Named matrix evaluation lemmas avoid choosing pointwise Pi
multiplication when evaluating a genuine square matrix expression. -/
theorem eval_smul {R C : Type} (u : P → ℂ)
    (a : MvPolynomial P ℂ) (M : Matrix R C (MvPolynomial P ℂ)) :
    (a • M).map (eval u)=eval u a • M.map (eval u) := by
  ext i j
  simp only [Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,map_mul]

/-- The determinant-cleared block expression at complex values. -/
noncomputable def clearedBlocks {R C : Type}
    (a : Matrix (Fin c) (Fin c) ℂ) (b : Matrix (Fin c) C ℂ)
    (d : Matrix R (Fin c) ℂ) (Z : Matrix R C ℂ) :
    Matrix (Fin c ⊕ R) (Fin c ⊕ C) ℂ :=
  a.det • fromBlocks a b d Z+fromBlocks 0 0 0 (d*a.adjugate*b)

theorem eval_numerator (Q : Matrix I I (MvPolynomial P ℂ)) (r e : Fin c ↪ I)
    (X : Matrix (Fin c) U (MvPolynomial P ℂ))
    (Y : Matrix U (Fin c) (MvPolynomial P ℂ))
    (Z : Matrix (Out r ⊕ U) (Out e ⊕ U) (MvPolynomial P ℂ))
    (v : P → ℂ) :
    (numerator Q r e X Y Z).map (eval v)=
      (clearedBlocks (A (Q.map (eval v)) r e)
        (B (Q.map (eval v)) r e (X.map (eval v)))
        (C (Q.map (eval v)) r e (Y.map (eval v))) (Z.map (eval v))).submatrix
          (SelectedSchurPivot.splitMarked (V:=U) r).symm
          (SelectedSchurPivot.splitMarked (V:=U) e).symm := by
  classical
  let a := liftA Q r e
  let b := liftB Q r e X
  let d := liftC Q r e Y
  have hdet : eval v a.det=(a.map (eval v)).det := by
    rw [RingHom.map_det,RingHom.mapMatrix_apply]
  have hadj : a.adjugate.map (eval v)=(a.map (eval v)).adjugate := by
    rw [← RingHom.mapMatrix_apply,RingHom.map_adjugate,RingHom.mapMatrix_apply]
  have H : (a.det • fromBlocks a b d Z+fromBlocks 0 0 0 (d*a.adjugate*b)).map (eval v)=
      clearedBlocks (a.map (eval v)) (b.map (eval v)) (d.map (eval v)) (Z.map (eval v)) := by
    rw [Matrix.map_add,eval_smul,Matrix.fromBlocks_map,Matrix.fromBlocks_map,
      Matrix.map_mul,Matrix.map_mul,hdet,hadj]
    simp [clearedBlocks]
  rw [eval_liftA,eval_liftB,eval_liftC] at H
  ext i j
  exact congrFun (congrFun H ((SelectedSchurPivot.splitMarked (V:=U) r).symm i))
    ((SelectedSchurPivot.splitMarked (V:=U) e).symm j)

theorem block_smul {R C : Type} (s : ℂ)
    (a : Matrix (Fin c) (Fin c) ℂ) (b : Matrix (Fin c) C ℂ)
    (d : Matrix R (Fin c) ℂ) (Z : Matrix R C ℂ) :
    fromBlocks (s • a) (s • b) (s • d) (s • Z)=
      s • fromBlocks a b d Z := by
  ext i j
  cases i <;> cases j <;> rfl

/-- The whole polynomial numerator has weight c+1. The empty
pivot is handled separately; it has determinant 1 and zero
Schur correction. -/
theorem cleared_scale {R C : Type} (s : ℂ)
    (a : Matrix (Fin c) (Fin c) ℂ) (b : Matrix (Fin c) C ℂ)
    (d : Matrix R (Fin c) ℂ) (Z : Matrix R C ℂ) :
    clearedBlocks (s • a) (s • b) (s • d) (s • Z)=
      s^(c+1) • clearedBlocks a b d Z := by
  classical
  have hcorr : (s • d)*(s • a).adjugate*(s • b)=
      s^(c+1) • (d*a.adjugate*b) := by
    by_cases hc : c=0
    · subst c
      ext i j
      simp [Matrix.mul_apply]
    · rw [Matrix.adjugate_smul,Fintype.card_fin,Matrix.smul_mul,Matrix.mul_smul,
        smul_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
      have hp : s*(s^(c-1))*s=s^(c+1) := by
        calc
          _ = s^(1+(c-1)+1) := by rw [pow_add,pow_add,pow_one,pow_one]
          _ = _ := by congr 1; omega
      rw [hp]
  unfold clearedBlocks
  rw [Matrix.det_smul,Fintype.card_fin,block_smul,hcorr,smul_add]
  have hpow : (s^c*a.det)*s=s^(c+1)*a.det := by rw [pow_succ]; ring
  rw [smul_smul,hpow,← smul_smul]
  congr 1
  simpa only [smul_zero] using
    (block_smul (R:=R) (C:=C) (c:=c) (s^(c+1)) 0 0 0 (d*a.adjugate*b))

/-- Evaluation scaling from the four genuinely homogeneous
inputs, including c=0. This is what the final normalized chart
uses; the inverse matrix is never a parameter. -/
theorem numerator_scale (Q : Matrix I I (MvPolynomial P ℂ)) (r e : Fin c ↪ I)
    (X : Matrix (Fin c) U (MvPolynomial P ℂ))
    (Y : Matrix U (Fin c) (MvPolynomial P ℂ))
    (Z : Matrix (Out r ⊕ U) (Out e ⊕ U) (MvPolynomial P ℂ))
    (v w : P → ℂ) (s : ℂ)
    (hQ : Q.map (eval w)=s • Q.map (eval v))
    (hX : X.map (eval w)=s • X.map (eval v))
    (hY : Y.map (eval w)=s • Y.map (eval v))
    (hZ : Z.map (eval w)=s • Z.map (eval v)) :
    (numerator Q r e X Y Z).map (eval w)=
      s^(c+1) • (numerator Q r e X Y Z).map (eval v) := by
  rw [eval_numerator,eval_numerator,hQ,hX,hY,hZ]
  have ha : A (s • Q.map (eval v)) r e=s • A (Q.map (eval v)) r e := rfl
  have hb : B (s • Q.map (eval v)) r e (s • X.map (eval v))=
      s • B (Q.map (eval v)) r e (X.map (eval v)) := by
    ext i j
    cases j <;> rfl
  have hd : C (s • Q.map (eval v)) r e (s • Y.map (eval v))=
      s • C (Q.map (eval v)) r e (Y.map (eval v)) := by
    ext i j
    cases i <;> rfl
  rw [ha,hb,hd,cleared_scale]
  rfl

theorem det_inv_eq_adjugate (a : Matrix (Fin c) (Fin c) ℂ)
    (h : a.det ≠ 0) : a.det • a⁻¹=a.adjugate := by
  classical
  calc
    _ = (a⁻¹*a)*a.adjugate := by
      rw [Matrix.mul_assoc,Matrix.mul_adjugate,Matrix.mul_smul,Matrix.mul_one]
    _ = _ := by rw [Matrix.nonsing_inv_mul a (isUnit_iff_ne_zero.mpr h),Matrix.one_mul]

/-- Reconstruction uses all the original entries, with a single
common scalar; this is sufficient for homogeneous radial equations. -/
theorem recovers [Fintype I] [Fintype U]
    (Q : Matrix I I (MvPolynomial P ℂ)) (r e : Fin c ↪ I)
    (X : Matrix (Fin c) U (MvPolynomial P ℂ))
    (Y : Matrix U (Fin c) (MvPolynomial P ℂ))
    (Z : Matrix (Out r ⊕ U) (Out e ⊕ U) (MvPolynomial P ℂ))
    (v : P → ℂ) (M : Matrix (I ⊕ U) (I ⊕ U) ℂ)
    (hQ : Q.map (eval v)=marked M)
    (hX : X.map (eval v)=Xof M r) (hY : Y.map (eval v)=Yof M e)
    (hZ : Z.map (eval v)=residual M r e)
    (hd : (A (marked M) r e).det ≠ 0) :
    (numerator Q r e X Y Z).map (eval v)=(A (marked M) r e).det • M := by
  classical
  let a := A (marked M) r e
  let b := B (marked M) r e (Xof M r)
  let d := C (marked M) r e (Yof M e)
  have ha : (liftA Q r e).map (eval v)=a := by rw [eval_liftA,hQ]; rfl
  have hb : (liftB Q r e X).map (eval v)=b := by rw [eval_liftB,hQ,hX]; rfl
  have hc : (liftC Q r e Y).map (eval v)=d := by rw [eval_liftC,hQ,hY]; rfl
  have hdet : eval v (liftA Q r e).det=a.det := by
    rw [RingHom.map_det,RingHom.mapMatrix_apply,ha]
  have hadj : (liftA Q r e).adjugate.map (eval v)=a.adjugate := by
    rw [← RingHom.mapMatrix_apply,RingHom.map_adjugate,RingHom.mapMatrix_apply,ha]
  have hprod : ((liftC Q r e Y)*(liftA Q r e).adjugate*(liftB Q r e X)).map
      (eval v)=d*a.adjugate*b := by
    rw [Matrix.map_mul,Matrix.map_mul,hc,hadj,hb]
  have htail : a.det • residual M r e+d*a.adjugate*b=a.det • Dof M r e := by
    change a.det • (Dof M r e-d*a⁻¹*b)+d*a.adjugate*b=_
    rw [smul_sub,← det_inv_eq_adjugate a hd,Matrix.mul_smul,Matrix.smul_mul]
    abel
  have hblocks : a.det • fromBlocks a b d (residual M r e)+
      fromBlocks 0 0 0 (d*a.adjugate*b)=
      a.det • fromBlocks a b d (Dof M r e) := by
    ext i j
    rcases i with i|i <;> rcases j with j|j
    · simp
    · simp
    · simp
    · exact congrFun (congrFun htail i) j
  have hmap :
      ((liftA Q r e).det • fromBlocks (liftA Q r e) (liftB Q r e X)
          (liftC Q r e Y) Z+
        fromBlocks 0 0 0 (liftC Q r e Y*(liftA Q r e).adjugate*liftB Q r e X)
        ).map (eval v)=a.det • fromBlocks a b d (Dof M r e) := by
    rw [← hblocks]
    rw [Matrix.map_add,eval_smul,Matrix.fromBlocks_map,Matrix.fromBlocks_map,
      ha,hb,hc,hZ,hdet,hprod]
    simp
  have hM : M.submatrix (SelectedSchurPivot.splitMarked (V:=U) r)
      (SelectedSchurPivot.splitMarked (V:=U) e)=fromBlocks a b d (Dof M r e) :=
    reindex_eq M r e
  ext i j
  let R := SelectedSchurPivot.splitMarked (V:=U) r
  let E := SelectedSchurPivot.splitMarked (V:=U) e
  have H := congrFun (congrFun hmap (R.symm i)) (E.symm j)
  rw [← hM] at H
  change eval v (numerator Q r e X Y Z i j)=a.det*M i j
  simpa only [Matrix.map_apply,Matrix.smul_apply,Matrix.submatrix_apply,
    Equiv.apply_symm_apply] using H

end Polynomial

#print axioms residual_corner
#print axioms rank_eq
#print axioms recovers
#print axioms eval_numerator
#print axioms numerator_scale

end ResearchVerification.Friedland.SquareH2.MarkedSchurReconstruction
