import Pairs
-- ResearchVerification.Friedland.SquareH2.NormalizedChartExclusion
section



/-! Finite normalized polynomial matrix covers. One actual nonzero
coordinate of each affine parametrization is fixed to 1; the
remaining parameter count is exactly one smaller. This interface
also applies to determinant-cleared Schur charts, whose outputs
may be nonzero scalar multiples of the original matrix rather than
literally the matrix itself. No independent inverse entries or
assumed genericity of the matrix coefficients are used. -/

namespace ResearchVerification.Friedland.SquareH2.NormalizedChartExclusion

open MvPolynomial
open scoped BigOperators

variable {P I J R : Type}

noncomputable def normalized (F : I → J → MvPolynomial P ℂ) (q : P)
    (i : I) (j : J) : MvPolynomial (ProjectiveLinearRadial.Param q) ℂ :=
  (MvPolynomial.aeval (ProjectiveLinearRadial.coord q)) (F i j)

/-- Specialize a coordinate to 1, leaving the actual values of
every other coordinate unchanged. -/
theorem coord_at_one (x : P → ℂ) (q : P) (hq : x q=1) (a : P) :
    eval (fun t : ProjectiveLinearRadial.Param q => x t.val)
      (ProjectiveLinearRadial.coord q a)=x a := by
  classical
  by_cases h : a=q
  · subst a
    simp [ProjectiveLinearRadial.coord,hq]
  · simp [ProjectiveLinearRadial.coord,h]

theorem normalized_eval (F : I → J → MvPolynomial P ℂ) (q : P)
    (x : P → ℂ) (hq : x q=1) (i : I) (j : J) :
    eval (fun t : ProjectiveLinearRadial.Param q => x t.val)
      (normalized F q i j)=eval x (F i j) := by
  have H :
      (MvPolynomial.aeval (fun t : ProjectiveLinearRadial.Param q => x t.val)).comp
        (MvPolynomial.aeval (ProjectiveLinearRadial.coord q))=
      MvPolynomial.aeval x := by
    ext a
    simp only [AlgHom.comp_apply,MvPolynomial.aeval_X,MvPolynomial.aeval_eq_eval]
    exact coord_at_one x q hq a
  simpa only [normalized,AlgHom.comp_apply,MvPolynomial.aeval_eq_eval] using
    DFunLike.congr_fun H (F i j)

/-- A uniform nonzero exclusion polynomial for any finite family
of matrix charts of affine dimension at most E, provided the
actual nonzero matrix has a representation up to nonzero scale
with at least one parameter equal to 1. In particular E equal
to the affine bound is allowed. -/
theorem exclusion {K : Type} [Fintype K] [Fintype I] [Fintype J] [Fintype R]
    (P : K → Type) [∀ k,Fintype (P k)]
    (F : ∀ k,I → J → MvPolynomial (P k) ℂ)
    (S : Set (Matrix I J ℂ)) (hI : Nonempty I)
    (hbudget : ∀ k,Fintype.card (P k) ≤ Fintype.card R)
    (hcover : ∀ M ∈ S,M ≠ 0 →
      ∃ (k : K) (x : P k → ℂ) (q : P k) (c : ℂ),
        x q=1 ∧ c ≠ 0 ∧ ∀ i j,eval x (F k i j)=c*M i j) :
    ∃ Q : MvPolynomial (R × (I ⊕ J)) ℂ,Q ≠ 0 ∧
      ∀ v : R × (I ⊕ J) → ℂ,eval v Q ≠ 0 →
        ∀ M ∈ S,
          (∀ r,(∑ i,∑ j,M i j*v (r,.inl i)*v (r,.inr j))=0) →
          M=0 := by
  classical
  let T := Σ k : K,P k
  have hb (a : T) : Fintype.card (ProjectiveLinearRadial.Param a.2) <
      Fintype.card R := by
    rw [ProjectiveLinearRadial.param_card]
    have hp : 0 < Fintype.card (P a.1) :=
      Fintype.card_pos_iff.mpr ⟨a.2⟩
    have h := hbudget a.1
    omega
  choose Q hQ hzero using fun a : T =>
    ScalarRadialIncidence.radial_relation (R:=R) (normalized (F a.1) a.2) hI (hb a)
  refine ⟨∏ a,Q a,Finset.prod_ne_zero_iff.mpr (fun a _ => hQ a),?_⟩
  intro v hv M hM hr
  rw [map_prod] at hv
  by_contra hn
  obtain ⟨k,x,q,c,hq,hc,hrep⟩ := hcover M hM hn
  let a : T := ⟨k,q⟩
  let u : ProjectiveLinearRadial.Param a.2 → ℂ := fun t => x t.val
  have he (i : I) (j : J) : eval u (normalized (F a.1) a.2 i j)=c*M i j :=
    (normalized_eval (F k) q x hq i j).trans (hrep i j)
  have hentry : ∃ i j,M i j ≠ 0 := by
    by_contra! H
    apply hn
    ext i j
    exact H i j
  obtain ⟨i,j,hij⟩ := hentry
  have hnon : ∃ i j,eval u (normalized (F a.1) a.2 i j) ≠ 0 :=
    ⟨i,j,by rw [he]; exact mul_ne_zero hc hij⟩
  have hrad (r : R) : (∑ i,∑ j,eval u (normalized (F a.1) a.2 i j)*
      v (r,.inl i)*v (r,.inr j))=0 := by
    simp_rw [he]
    calc
      _ = c*(∑ i,∑ j,M i j*v (r,.inl i)*v (r,.inr j)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = 0 := by rw [hr r,mul_zero]
  exact (Finset.prod_ne_zero_iff.mp hv a (Finset.mem_univ a))
    (hzero a u v hnon hrad)

/-- A convenient way to obtain a normalized witness for a
polynomial chart: some coordinates scale by c, the others are
basis coefficients left fixed, and the whole chart scales by a
positive power of c. No assumption of ordinary total homogeneity. -/
def rescale (w : P → Bool) (c : ℂ) (x : P → ℂ) : P → ℂ :=
  fun a => if w a then c*x a else x a

theorem normalize_weighted (F : I → J → MvPolynomial P ℂ)
    (w : P → Bool) (d : ℕ) (hd : 0<d)
    (hs : ∀ (c : ℂ) (x : P → ℂ) i j,
      eval (rescale w c x) (F i j)=c^d*eval x (F i j))
    (x : P → ℂ) (h : ∃ i j,eval x (F i j) ≠ 0) :
    ∃ (q : P) (u : P → ℂ) (c : ℂ),u q=1 ∧ c ≠ 0 ∧
      ∀ i j,eval u (F i j)=c*eval x (F i j) := by
  classical
  have hex : ∃ q,w q=true ∧ x q ≠ 0 := by
    by_contra! H
    have he : rescale w 0 x=x := by
      funext a
      cases hw : w a
      · simp [rescale,hw]
      · simp [rescale,hw,H a hw]
    obtain ⟨i,j,hij⟩ := h
    have hh := hs 0 x i j
    rw [he,zero_pow (Nat.ne_of_gt hd),zero_mul] at hh
    exact hij hh
  obtain ⟨q,hq,hx⟩ := hex
  refine ⟨q,rescale w (x q)⁻¹ x,(x q)⁻¹ ^ d,?_,
    pow_ne_zero _ (inv_ne_zero hx),?_⟩
  · simp [rescale,hq,hx]
  · exact hs (x q)⁻¹ x


end ResearchVerification.Friedland.SquareH2.NormalizedChartExclusion

end

-- ResearchVerification.Friedland.SquareH2.SelectedSchurPivot
section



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


end ResearchVerification.Friedland.SquareH2.SelectedSchurPivot

end

-- ResearchVerification.Friedland.SquareH2.ZeroCornerStripRank
section


/-! Exact rank of the zero marked-corner residual. This is the
linear algebra behind the x,y,z rank strata of the structured
two-plane bound. Both selected strips are actual basis rows or
columns; the residual core is a genuine matrix after eliminating
their coefficients, not independently assigned quotient entries. -/

namespace ResearchVerification.Friedland.SquareH2.ZeroCornerStripRank

open Matrix
open scoped BigOperators Matrix Classical

variable {I J U V X Y : Type}

def stack (D : Matrix Y X ℂ) (F : Matrix U X ℂ) : Matrix (Y ⊕ U) X ℂ :=
  fun i j => i.elim (fun y => D y j) (fun u => F u j)

def normal (B : Matrix I X ℂ) (C : Matrix Y J ℂ)
    (D : Matrix Y X ℂ) (E : Matrix Y V ℂ) (F : Matrix U X ℂ)
    (H : Matrix U V ℂ) : Matrix (I ⊕ (Y ⊕ U)) (X ⊕ (J ⊕ V)) ℂ :=
  fromBlocks B 0 (stack D F) (fromBlocks C E 0 H)

theorem rank_full_column [Fintype I] [Fintype X] [DecidableEq X]
    (B : Matrix I X ℂ) (L : Matrix X I ℂ) (h : L*B=1) :
    B.rank=Fintype.card X := by
  apply le_antisymm B.rank_le_card_width
  have H := Matrix.rank_mul_le_right L B
  rw [h,Matrix.rank_one] at H
  exact H

theorem rank_full_row [Fintype Y] [Fintype J] [DecidableEq Y]
    (C : Matrix Y J ℂ) (R : Matrix J Y ℂ) (h : C*R=1) :
    C.rank=Fintype.card Y := by
  apply le_antisymm C.rank_le_card_height
  have H := Matrix.rank_mul_le_left C R
  rw [h,Matrix.rank_one] at H
  exact H

/-- Once the two strips have been concentrated on their selected
basis coordinates, all coupling to those pivot strips can be removed
by genuine triangular row and column operations. -/
theorem normal_rank [Fintype I] [Fintype J] [Fintype U] [Fintype V]
    [Fintype X] [Fintype Y]
    (B : Matrix I X ℂ) (C : Matrix Y J ℂ)
    (D : Matrix Y X ℂ) (E : Matrix Y V ℂ) (F : Matrix U X ℂ)
    (H : Matrix U V ℂ)
    (LB : Matrix X I ℂ) (RC : Matrix J Y ℂ)
    (hB : LB*B=1) (hC : C*RC=1) :
    (normal B C D E F H).rank=Fintype.card X+Fintype.card Y+H.rank := by
  classical
  let N : Matrix (I ⊕ (Y ⊕ U)) (X ⊕ (J ⊕ V)) ℂ :=
    fromBlocks B 0 0 (fromBlocks C 0 0 H)
  let L : Matrix (I ⊕ (Y ⊕ U)) (I ⊕ (Y ⊕ U)) ℂ :=
    fromBlocks 1 0 (stack D F*LB) 1
  let R₀ : Matrix (J ⊕ V) (J ⊕ V) ℂ := fromBlocks 1 (RC*E) 0 1
  let R : Matrix (X ⊕ (J ⊕ V)) (X ⊕ (J ⊕ V)) ℂ :=
    fromBlocks 1 0 0 R₀
  have hR₀ : R₀.det ≠ 0 := by
    dsimp [R₀]
    rw [Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,Matrix.det_one,mul_one]
    exact one_ne_zero
  have hR : R.det ≠ 0 := by
    dsimp [R]
    rw [Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,one_mul]
    exact hR₀
  have hL : L.det ≠ 0 := by
    dsimp [L]
    rw [Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,Matrix.det_one,one_mul]
    exact one_ne_zero
  have hNR : N*R=fromBlocks B 0 0 (fromBlocks C E 0 H) := by
    simp only [N,R,R₀,Matrix.fromBlocks_multiply,Matrix.mul_one,
      Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,← Matrix.mul_assoc,hC,
      Matrix.one_mul]
  have hM : normal B C D E F H=L*(N*R) := by
    rw [hNR]
    simp only [normal,L,Matrix.fromBlocks_multiply,Matrix.one_mul,
      Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,Matrix.mul_assoc,hB,
      Matrix.mul_one]
  rw [hM,Matrix.rank_mul_eq_right_of_det_ne_zero L _ hL,
    Matrix.rank_mul_eq_left_of_det_ne_zero R N hR]
  change (fromBlocks B (0 : Matrix I (J ⊕ V) ℂ)
    (0 : Matrix (Y ⊕ U) X ℂ)
    (fromBlocks C (0 : Matrix Y V ℂ) (0 : Matrix U J ℂ) H)).rank=_
  rw [SchurRank.diagonal_rank,SchurRank.diagonal_rank,
    rank_full_column B LB hB,rank_full_row C RC hC]
  omega

/-- Interchange the first two column blocks. -/
def reorder (X J V : Type) : X ⊕ (J ⊕ V) ≃ J ⊕ (X ⊕ V) where
  toFun
    | .inl x => .inr (.inl x)
    | .inr (.inl j) => .inl j
    | .inr (.inr v) => .inr (.inr v)
  invFun
    | .inl j => .inr (.inl j)
    | .inr (.inl x) => .inl x
    | .inr (.inr v) => .inr (.inr v)
  left_inv := by rintro (x|j|v) <;> rfl
  right_inv := by rintro (j|x|v) <;> rfl

/-- With the two basis strips fixed, the remaining three blocks
of the core are free; the fourth is determined by this residual. -/
noncomputable def core [Fintype X] [Fintype Y]
    (L : Matrix U Y ℂ) (R : Matrix X V ℂ)
    (D₁₁ : Matrix Y X ℂ) (D₁₂ : Matrix Y V ℂ)
    (D₂₁ : Matrix U X ℂ) (D₂₂ : Matrix U V ℂ) : Matrix U V ℂ :=
  D₂₂-L*D₁₂-(D₂₁-L*D₁₁)*R

noncomputable def expanded [Fintype X] [Fintype Y]
    (B : Matrix I X ℂ) (C : Matrix Y J ℂ) (L : Matrix U Y ℂ)
    (R : Matrix X V ℂ) (D₁₁ : Matrix Y X ℂ) (D₁₂ : Matrix Y V ℂ)
    (D₂₁ : Matrix U X ℂ) (D₂₂ : Matrix U V ℂ) :
    Matrix (I ⊕ (Y ⊕ U)) (J ⊕ (X ⊕ V)) ℂ :=
  fromBlocks 0
    (fun i j => j.elim (B i) ((B*R) i))
    (stack C (L*C))
    (fromBlocks D₁₁ D₁₂ D₂₁ D₂₂)

theorem stack_mul [Fintype X] (A : Matrix Y X ℂ) (B : Matrix U X ℂ)
    (C : Matrix X J ℂ) : stack A B*C=stack (A*C) (B*C) := by
  ext i j
  cases i <;> rfl

theorem stack_fromBlocks_mul [Fintype Y] [Fintype U]
    (A : Matrix Y X ℂ) (B : Matrix U X ℂ) (L : Matrix U Y ℂ) :
    (fromBlocks (1 : Matrix Y Y ℂ) 0 L (1 : Matrix U U ℂ))*stack A B=
      stack A (L*A+B) := by
  classical
  ext i j
  cases i <;> simp [stack,Matrix.mul_apply,Fintype.sum_sum_type,Matrix.one_apply]

/-- The actual zero-corner matrix with strip coefficient blocks L,R
has rank x+y+rank(core). This proves the exact geometric rank
decomposition used by the parameter-count argument. -/
theorem expanded_rank [Fintype I] [Fintype J] [Fintype U] [Fintype V]
    [Fintype X] [Fintype Y]
    (B : Matrix I X ℂ) (C : Matrix Y J ℂ) (L : Matrix U Y ℂ)
    (R : Matrix X V ℂ) (D₁₁ : Matrix Y X ℂ) (D₁₂ : Matrix Y V ℂ)
    (D₂₁ : Matrix U X ℂ) (D₂₂ : Matrix U V ℂ)
    (LB : Matrix X I ℂ) (RC : Matrix J Y ℂ) (hB : LB*B=1) (hC : C*RC=1) :
    (expanded B C L R D₁₁ D₁₂ D₂₁ D₂₂).rank=
      Fintype.card X+Fintype.card Y+(core L R D₁₁ D₁₂ D₂₁ D₂₂).rank := by
  classical
  let E := expanded B C L R D₁₁ D₁₂ D₂₁ D₂₂
  let L₀ : Matrix (Y ⊕ U) (Y ⊕ U) ℂ := fromBlocks 1 0 (-L) 1
  let R₀ : Matrix (X ⊕ V) (X ⊕ V) ℂ := fromBlocks 1 (-R) 0 1
  let LL : Matrix (I ⊕ (Y ⊕ U)) (I ⊕ (Y ⊕ U)) ℂ :=
    fromBlocks 1 0 0 L₀
  let RR : Matrix (J ⊕ (X ⊕ V)) (J ⊕ (X ⊕ V)) ℂ :=
    fromBlocks 1 0 0 R₀
  have hL₀ : L₀.det ≠ 0 := by
    dsimp [L₀]
    rw [Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,Matrix.det_one,mul_one]
    exact one_ne_zero
  have hR₀ : R₀.det ≠ 0 := by
    dsimp [R₀]
    rw [Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,Matrix.det_one,mul_one]
    exact one_ne_zero
  have hLL : LL.det ≠ 0 := by
    dsimp [LL]
    rw [Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,one_mul]
    exact hL₀
  have hRR : RR.det ≠ 0 := by
    dsimp [RR]
    rw [Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,one_mul]
    exact hR₀
  let B₀ : Matrix I (X ⊕ V) ℂ := fun i j => j.elim (B i) ((B*R) i)
  let B₁ : Matrix I (X ⊕ V) ℂ := fun i j => j.elim (B i) (fun _ => 0)
  have hrow : B₀*R₀=B₁ := by
    ext i j
    rw [Matrix.mul_apply,Fintype.sum_sum_type]
    rcases j with j|j
    · change (∑ k : X,B i k*(1 : Matrix X X ℂ) k j)+
          (∑ k : V,(B*R) i k*(0 : Matrix V X ℂ) k j)=B i j
      simp [Matrix.one_apply,mul_ite]
    · change (∑ k : X,B i k*(-R k j))+
          (∑ k : V,(B*R) i k*(1 : Matrix V V ℂ) k j)=0
      have H : (∑ k : X,B i k*(-R k j))=-(B*R) i j := by
        rw [Matrix.mul_apply,← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro k _
        ring
      rw [H]
      simp [Matrix.one_apply,mul_ite]
  have hcol : L₀*stack C (L*C)=stack C (0 : Matrix U J ℂ) := by
    rw [show L₀=fromBlocks 1 0 (-L) 1 from rfl,stack_fromBlocks_mul]
    simp
  have hD : L₀*fromBlocks D₁₁ D₁₂ D₂₁ D₂₂*R₀=
      fromBlocks D₁₁ (D₁₂-D₁₁*R) (D₂₁-L*D₁₁) (core L R D₁₁ D₁₂ D₂₁ D₂₂) := by
    simp only [L₀,R₀,Matrix.fromBlocks_multiply,Matrix.one_mul,Matrix.mul_one,
      Matrix.zero_mul,Matrix.mul_zero,add_zero,Matrix.neg_mul,Matrix.mul_neg,
      core,sub_eq_add_neg]
    congr 1 <;> abel
  have htrans : (LL*E*RR).submatrix (Equiv.refl (I ⊕ (Y ⊕ U))) (reorder X J V)=
      normal B C D₁₁ (D₁₂-D₁₁*R) (D₂₁-L*D₁₁)
        (core L R D₁₁ D₁₂ D₂₁ D₂₂) := by
    have H : LL*E*RR=fromBlocks (0 : Matrix I J ℂ)
        (fun (i : I) (j : X ⊕ V) => j.elim (B i) (fun _ => 0))
        (stack C (0 : Matrix U J ℂ))
        (fromBlocks D₁₁ (D₁₂-D₁₁*R) (D₂₁-L*D₁₁)
          (core L R D₁₁ D₁₂ D₂₁ D₂₂)) := by
      change fromBlocks (1 : Matrix I I ℂ) 0 0 L₀ *
        fromBlocks (0 : Matrix I J ℂ) B₀ (stack C (L*C))
          (fromBlocks D₁₁ D₁₂ D₂₁ D₂₂) *
        fromBlocks (1 : Matrix J J ℂ) 0 0 R₀ =
          fromBlocks (0 : Matrix I J ℂ) B₁ (stack C (0 : Matrix U J ℂ))
            (fromBlocks D₁₁ (D₁₂-D₁₁*R) (D₂₁-L*D₁₁)
              (core L R D₁₁ D₁₂ D₂₁ D₂₂))
      simp [Matrix.fromBlocks_multiply,hrow,hcol,hD]
    rw [H]
    ext a b
    rcases a with a|a|a <;> rcases b with b|b|b <;> rfl
  have h := normal_rank B C D₁₁ (D₁₂-D₁₁*R) (D₂₁-L*D₁₁)
    (core L R D₁₁ D₁₂ D₂₁ D₂₂) LB RC hB hC
  rw [← htrans,Matrix.rank_submatrix,Matrix.rank_mul_eq_left_of_det_ne_zero RR _ hRR,
    Matrix.rank_mul_eq_right_of_det_ne_zero LL _ hLL] at h
  exact h


end ResearchVerification.Friedland.SquareH2.ZeroCornerStripRank

end

-- ResearchVerification.Friedland.SquareH2.AffineRowRankChart
section



/-! The affine (including zero rank) form of the already checked
projective row rank charts. A selected basis has identity rows, and
only its genuinely free entries and unselected row coefficients are
parameters. Later projectivization normalizes one nonzero entry of
a homogeneous coefficient family, not an arbitrary inverse entry. -/

namespace ResearchVerification.Friedland.SquareH2.AffineRowRankChart

open MvPolynomial
open scoped BigOperators Classical

variable {I J : Type} {h : ℕ}

abbrev Param (e : Fin h ↪ I) :=
  (KernelPivotChart.Outside e × Fin h) ⊕ (Fin h × J)

noncomputable def first (e : Fin h ↪ I) (i : I) (l : Fin h) :
    MvPolynomial (Param (J:=J) e) ℂ := by
  classical
  exact if hi : i ∈ Set.range e then
    C (if Classical.choose hi=l then 1 else 0)
  else X (.inl (⟨i,hi⟩,l))

noncomputable def second (e : Fin h ↪ I) (l : Fin h) (j : J) :
    MvPolynomial (Param (J:=J) e) ℂ :=
  X (.inr (l,j))

noncomputable def chart (e : Fin h ↪ I) (i : I) (j : J) :
    MvPolynomial (Param (J:=J) e) ℂ :=
  ∑ l,first e i l*second e l j

def pack (e : Fin h ↪ I) (A : I → Fin h → ℂ) (B : Fin h → J → ℂ) :
    Param (J:=J) e → ℂ :=
  Sum.elim (fun q => A q.1.val q.2) (fun q => B q.1 q.2)

theorem first_eval (e : Fin h ↪ I) (A : I → Fin h → ℂ) (B : Fin h → J → ℂ)
    (hA : ∀ l k,A (e l) k=if l=k then 1 else 0) (i : I) (l : Fin h) :
    eval (pack e A B) (first e i l)=A i l := by
  classical
  by_cases hi : i ∈ Set.range e
  · have H := hA (Classical.choose hi) l
    rw [Classical.choose_spec hi] at H
    simp [first,hi,H]
  · simp [first,hi,pack]

theorem chart_eval (e : Fin h ↪ I) (A : I → Fin h → ℂ) (B : Fin h → J → ℂ)
    (hA : ∀ l k,A (e l) k=if l=k then 1 else 0) (i : I) (j : J) :
    eval (pack e A B) (chart e i j)=∑ l,A i l*B l j := by
  simp only [chart,map_sum,map_mul,first_eval e A B hA,second,eval_X]
  rfl

/-- Every actual rank stratum, including the zero matrix, is covered. -/
theorem covers [Fintype I] [Fintype J] (M : Matrix I J ℂ) :
    ∃ (e : Fin M.rank ↪ I) (u : Param (J:=J) e → ℂ),
      ∀ i j,eval u (chart e i j)=M i j := by
  classical
  obtain ⟨e,A,B,hfac,hA,_⟩ := RowRankCharts.row_factor M
  refine ⟨e,pack e A B,?_⟩
  intro i j
  rw [chart_eval e A B hA,hfac]

open scoped Classical in
theorem card_param [Fintype I] [Fintype J] (e : Fin h ↪ I) :
    Nat.card (Param (J:=J) e)=h*(Fintype.card I+Fintype.card J-h) := by
  have hI : h ≤ Fintype.card I := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective e e.injective
  have H : Nat.card (Param (J:=J) e)=
      (Fintype.card I-h)*h+h*Fintype.card J := by
    rw [Nat.card_sum,Nat.card_prod,Nat.card_prod]
    simp only [Nat.card_eq_fintype_card,MultiRadialFiniteCover.outside_card,Fintype.card_fin]
  rw [H]
  obtain ⟨d,hd⟩ : ∃ d,Fintype.card I=h+d := ⟨Fintype.card I-h,by omega⟩
  rw [hd,show h+d-h=d by omega,
    show h+d+Fintype.card J-h=d+Fintype.card J by omega]
  ring

/-- Genuine rank-size strips have a left/right inverse. No
additional independent coefficient is introduced by this theorem. -/
theorem left_inverse [Fintype I] [Fintype J] (M : Matrix I J ℂ)
    (h : M.rank=Fintype.card J) :
    ∃ L : Matrix J I ℂ,L*M=1 := by
  classical
  have hT : M.transpose.rank=Fintype.card J := by rw [Matrix.rank_transpose,h]
  change Module.finrank ℂ (LinearMap.range M.transpose.mulVecLin)=Fintype.card J at hT
  have hs : Function.Surjective M.transpose.mulVec := by
    change Function.Surjective M.transpose.mulVecLin
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [hT,Module.finrank_pi]
  obtain ⟨N,hN⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hs
  refine ⟨N.transpose,?_⟩
  have H := congrArg Matrix.transpose hN
  simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_one] using H

theorem right_inverse [Fintype I] [Fintype J] (M : Matrix I J ℂ)
    (h : M.rank=Fintype.card I) :
    ∃ R : Matrix J I ℂ,M*R=1 := by
  classical
  have hs : Function.Surjective M.mulVec := by
    change Function.Surjective M.mulVecLin
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    change M.rank=Module.finrank ℂ (I → ℂ)
    rw [h,Module.finrank_pi]
  exact Matrix.mulVec_surjective_iff_exists_right_inverse.mp hs


end ResearchVerification.Friedland.SquareH2.AffineRowRankChart

end

-- ResearchVerification.Friedland.SquareH2.ZeroCornerCharts
section



/-! Finite polynomial charts for the zero marked-corner matrix.
A chart selects actual bases of the two strips and of the remaining
core. The other three pieces of the core are free. Its count is the
residualCost in PairIncidenceArithmetic, before projectivization.
This is a chart of actual matrices, not a free choice of Schur entries. -/

namespace ResearchVerification.Friedland.SquareH2.ZeroCornerCharts

open MvPolynomial Matrix
open scoped BigOperators Matrix Classical

variable {I J U V : Type} {x y z : ℕ}

abbrev Out {k : ℕ} {T : Type} (e : Fin k ↪ T) := KernelPivotChart.Outside e

structure Pattern (U V : Type) (x y z : ℕ) where
  e : Fin x ↪ V
  f : Fin y ↪ U
  h : Fin z ↪ Out f

abbrev FreeCore (w : Pattern U V x y z) :=
  (Fin y × Fin x) ⊕ ((Fin y × Out w.e) ⊕ (Out w.f × Fin x))

abbrev Param (I J : Type) (w : Pattern U V x y z) :=
  AffineRowRankChart.Param (J:=I) w.e ⊕
    (AffineRowRankChart.Param (J:=J) w.f ⊕
      (FreeCore w ⊕ AffineRowRankChart.Param (J:=Out w.e) w.h))

def liftB (w : Pattern U V x y z) :
    AffineRowRankChart.Param (J:=I) w.e → Param I J w := Sum.inl

def liftC (w : Pattern U V x y z) :
    AffineRowRankChart.Param (J:=J) w.f → Param I J w := fun a => .inr (.inl a)

def liftH (w : Pattern U V x y z) :
    AffineRowRankChart.Param (J:=Out w.e) w.h → Param I J w :=
  fun a => .inr (.inr (.inr a))

noncomputable def Bp (w : Pattern U V x y z) :
    Matrix I (Fin x) (MvPolynomial (Param I J w) ℂ) :=
  fun i a => rename (liftB w) (AffineRowRankChart.second w.e a i)

noncomputable def Cp (w : Pattern U V x y z) :
    Matrix (Fin y) J (MvPolynomial (Param I J w) ℂ) :=
  fun a j => rename (liftC w) (AffineRowRankChart.second w.f a j)

noncomputable def R (w : Pattern U V x y z) :
    Matrix (Fin x) (Out w.e) (MvPolynomial (Param I J w) ℂ) :=
  fun a j => X (liftB w (.inl (j,a)))

noncomputable def L (w : Pattern U V x y z) :
    Matrix (Out w.f) (Fin y) (MvPolynomial (Param I J w) ℂ) :=
  fun i a => X (liftC w (.inl (i,a)))

noncomputable def D11 (w : Pattern U V x y z) :
    Matrix (Fin y) (Fin x) (MvPolynomial (Param I J w) ℂ) :=
  fun i j => X (.inr (.inr (.inl (.inl (i,j)))))

noncomputable def D12 (w : Pattern U V x y z) :
    Matrix (Fin y) (Out w.e) (MvPolynomial (Param I J w) ℂ) :=
  fun i j => X (.inr (.inr (.inl (.inr (.inl (i,j))))))

noncomputable def D21 (w : Pattern U V x y z) :
    Matrix (Out w.f) (Fin x) (MvPolynomial (Param I J w) ℂ) :=
  fun i j => X (.inr (.inr (.inl (.inr (.inr (i,j))))))

noncomputable def H (w : Pattern U V x y z) :
    Matrix (Out w.f) (Out w.e) (MvPolynomial (Param I J w) ℂ) :=
  fun i j => rename (liftH w) (AffineRowRankChart.chart w.h i j)

noncomputable def D22 (w : Pattern U V x y z) :
    Matrix (Out w.f) (Out w.e) (MvPolynomial (Param I J w) ℂ) :=
  H w+L w*D12 w+(D21 w-L w*D11 w)*R w

noncomputable def reordered (w : Pattern U V x y z) :
    Matrix (I ⊕ (Fin y ⊕ Out w.f)) (J ⊕ (Fin x ⊕ Out w.e))
      (MvPolynomial (Param I J w) ℂ) :=
  let b := Bp (I:=I) (J:=J) w
  let c := Cp (I:=I) (J:=J) w
  let rr := R (I:=I) (J:=J) w
  let ll := L (I:=I) (J:=J) w
  fromBlocks 0
    (fun i j => j.elim (b i) ((b*rr) i))
    (fun i j => i.elim (fun a => c a j) (fun a => (ll*c) a j))
    (fromBlocks (D11 w) (D12 w) (D21 w) (D22 w))

noncomputable def chart (w : Pattern U V x y z) :
    Matrix (I ⊕ U) (J ⊕ V) (MvPolynomial (Param I J w) ℂ) :=
  (reordered w).submatrix
    ((Equiv.refl I).sumCongr (SelectedSchurPivot.split w.f).symm)
    ((Equiv.refl J).sumCongr (SelectedSchurPivot.split w.e).symm)

def pack (w : Pattern U V x y z)
    (b : AffineRowRankChart.Param (J:=I) w.e → ℂ)
    (c : AffineRowRankChart.Param (J:=J) w.f → ℂ)
    (A : Matrix (Fin y) (Fin x) ℂ) (B : Matrix (Fin y) (Out w.e) ℂ)
    (C : Matrix (Out w.f) (Fin x) ℂ)
    (h : AffineRowRankChart.Param (J:=Out w.e) w.h → ℂ) :
    Param I J w → ℂ :=
  Sum.elim b (Sum.elim c (Sum.elim
    (Sum.elim (fun q => A q.1 q.2)
      (Sum.elim (fun q => B q.1 q.2) (fun q => C q.1 q.2))) h))

open scoped Classical in
/-- The affine parameter count, with each real core entry counted
once. In particular no variables are charged for the inverse matrices
used solely in the rank proof. -/
theorem card_param [Fintype I] [Fintype J] [Fintype U] [Fintype V]
    (w : Pattern U V x y z) :
    Nat.card (Param I J w)=
      x*(Fintype.card V+Fintype.card I-x)+
      y*(Fintype.card U+Fintype.card J-y)+
      (y*x+y*(Fintype.card V-x)+(Fintype.card U-y)*x)+
      z*((Fintype.card U-y)+(Fintype.card V-x)-z) := by
  classical
  have he := MultiRadialFiniteCover.outside_card w.e
  have hf := MultiRadialFiniteCover.outside_card w.f
  have hb := AffineRowRankChart.card_param (J:=I) w.e
  have hc := AffineRowRankChart.card_param (J:=J) w.f
  have hh := AffineRowRankChart.card_param (J:=Out w.e) w.h
  let A := AffineRowRankChart.Param (J:=I) w.e
  let B := AffineRowRankChart.Param (J:=J) w.f
  let C := FreeCore w
  let D := AffineRowRankChart.Param (J:=Out w.e) w.h
  have hsum : Nat.card (Param I J w)=Nat.card A+(Nat.card B+(Nat.card C+Nat.card D)) := by
    change Nat.card (A ⊕ (B ⊕ (C ⊕ D)))=_
    rw [Nat.card_sum (α:=A) (β:=B ⊕ (C ⊕ D)),
      Nat.card_sum (α:=B) (β:=C ⊕ D),Nat.card_sum (α:=C) (β:=D)]
  have hC : Nat.card C=y*x+y*(Fintype.card V-x)+(Fintype.card U-y)*x := by
    change Nat.card ((Fin y × Fin x) ⊕ ((Fin y × Out w.e) ⊕ (Out w.f × Fin x)))=_
    rw [Nat.card_eq_fintype_card]
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
      MultiRadialFiniteCover.outside_card,Nat.add_assoc]
  have hD : Nat.card D=z*((Fintype.card U-y)+(Fintype.card V-x)-z) := by
    rw [show Nat.card D=Nat.card (AffineRowRankChart.Param (J:=Out w.e) w.h) from rfl,hh,hf,he]
  rw [hsum,show Nat.card A=_ from hb,show Nat.card B=_ from hc,hC,hD]
  ring

/-- The reconstructed fourth core block is exactly the actual one.
This elementary identity is separate from the rank argument. -/
theorem reconstruct_core {X Y U' V' : Type} [Fintype X] [Fintype Y]
    (L : Matrix U' Y ℂ) (R : Matrix X V' ℂ)
    (A : Matrix Y X ℂ) (B : Matrix Y V' ℂ)
    (C : Matrix U' X ℂ) (D : Matrix U' V' ℂ) :
    ZeroCornerStripRank.core L R A B C D+L*B+(C-L*A)*R=D := by
  unfold ZeroCornerStripRank.core
  abel

set_option maxHeartbeats 5000000 in
/-- Actual chart coverage for the zero-corner stratum. The chosen
strip ranks are B.rank and C.rank, and the residual core has the
actual remaining rank. -/
theorem covers_bounded [Fintype I] [Fintype J] [Fintype U] [Fintype V]
    (B : Matrix I V ℂ) (C : Matrix U J ℂ) (D : Matrix U V ℂ) :
    ∃ (z : ℕ) (w : Pattern U V B.transpose.rank C.rank z)
      (u : Param I J w → ℂ),
      (fromBlocks (0 : Matrix I J ℂ) B C D).rank=B.rank+C.rank+z ∧
      z ≤ Fintype.card U-C.rank ∧ z ≤ Fintype.card V-B.transpose.rank ∧
      ∀ i j,eval u (chart w i j)=(fromBlocks (0 : Matrix I J ℂ) B C D) i j := by
  classical
  obtain ⟨e,BR,Bbasis,hB,hBe,_⟩ := RowRankCharts.row_factor B.transpose
  obtain ⟨f,CL,Cbasis,hC,hCf,_⟩ := RowRankCharts.row_factor C
  let B₀ : Matrix I (Fin B.transpose.rank) ℂ := fun i a => Bbasis a i
  let C₀ : Matrix (Fin C.rank) J ℂ := Cbasis
  let R₀ : Matrix (Fin B.transpose.rank) (Out e) ℂ := fun a j => BR j.val a
  let L₀ : Matrix (Out f) (Fin C.rank) ℂ := fun i a => CL i.val a
  let A₁₁ : Matrix (Fin C.rank) (Fin B.transpose.rank) ℂ := D.submatrix f e
  let A₁₂ : Matrix (Fin C.rank) (Out e) ℂ := D.submatrix f Subtype.val
  let A₂₁ : Matrix (Out f) (Fin B.transpose.rank) ℂ := D.submatrix Subtype.val e
  let A₂₂ : Matrix (Out f) (Out e) ℂ := D.submatrix Subtype.val Subtype.val
  let H₀ := ZeroCornerStripRank.core L₀ R₀ A₁₁ A₁₂ A₂₁ A₂₂
  let z := H₀.rank
  obtain ⟨h,v,hH⟩ := AffineRowRankChart.covers H₀
  let w : Pattern U V B.transpose.rank C.rank z := ⟨e,f,h⟩
  let b := AffineRowRankChart.pack e BR Bbasis
  let c := AffineRowRankChart.pack f CL Cbasis
  let u := pack w b c A₁₁ A₁₂ A₂₁ v
  let M := fromBlocks (0 : Matrix I J ℂ) B C D
  let E := (Equiv.refl I).sumCongr (SelectedSchurPivot.split f)
  let F := (Equiv.refl J).sumCongr (SelectedSchurPivot.split e)
  have hBr (i : I) (a : Fin B.transpose.rank) : B i (e a)=B₀ i a := by
    have H := hB (e a) i
    simpa [B₀,hBe] using H
  have hCr (a : Fin C.rank) (j : J) : C (f a) j=C₀ a j := by
    have H := hC (f a) j
    simpa [C₀,hCf] using H
  let BR₀ : Matrix (Fin B.transpose.rank) V ℂ := fun a j => BR j a
  let CL₀ : Matrix U (Fin C.rank) ℂ := CL
  have hBf : B=B₀*BR₀ := by
    ext i j
    rw [Matrix.mul_apply]
    simpa [B₀,BR₀,mul_comm] using hB j i
  have hCf' : C=CL₀*C₀ := by
    ext i j
    exact hC i j
  have hB0 : B₀.rank=Fintype.card (Fin B.transpose.rank) := by
    apply le_antisymm B₀.rank_le_card_width
    have H := congrArg Matrix.rank hBf
    rw [Fintype.card_fin]
    exact (Matrix.rank_transpose B).le.trans (H.le.trans (Matrix.rank_mul_le_left B₀ BR₀))
  have hC0 : C₀.rank=Fintype.card (Fin C.rank) := by
    apply le_antisymm C₀.rank_le_card_height
    have H := congrArg Matrix.rank hCf'
    rw [Fintype.card_fin]
    exact H.le.trans (Matrix.rank_mul_le_right CL₀ C₀)
  obtain ⟨LB,hLB⟩ := AffineRowRankChart.left_inverse B₀ hB0
  obtain ⟨RC,hRC⟩ := AffineRowRankChart.right_inverse C₀ hC0
  have hM : M.submatrix E F=
      ZeroCornerStripRank.expanded B₀ C₀ L₀ R₀ A₁₁ A₁₂ A₂₁ A₂₂ := by
    ext i j
    rcases i with i|i|i <;> rcases j with j|j|j
    · rfl
    · exact hBr i j
    · change B i j.val=(B₀*R₀) i j
      exact congrFun (congrFun hBf i) j.val
    · exact hCr i j
    · rfl
    · rfl
    · change C i.val j=(L₀*C₀) i j
      exact congrFun (congrFun hCf' i.val) j
    · rfl
    · rfl
  have hr := ZeroCornerStripRank.expanded_rank B₀ C₀ L₀ R₀
    A₁₁ A₁₂ A₂₁ A₂₂ LB RC hLB hRC
  rw [← hM,Matrix.rank_submatrix] at hr
  have hRank : M.rank=B.rank+C.rank+z := by
    simp only [Fintype.card_fin] at hr
    have H := Matrix.rank_transpose B
    change M.rank=B.transpose.rank+C.rank+z at hr
    omega
  have hmapB : (Bp (I:=I) (J:=J) w).map (eval u)=B₀ := by
    ext i j
    simp [Bp,AffineRowRankChart.second,u,pack,b,w,liftB,AffineRowRankChart.pack,B₀]
  have hmapC : (Cp (I:=I) (J:=J) w).map (eval u)=C₀ := by
    ext i j
    simp [Cp,AffineRowRankChart.second,u,pack,c,w,liftC,AffineRowRankChart.pack,C₀]
  have hmapL : (L (I:=I) (J:=J) w).map (eval u)=L₀ := by
    ext i j
    simp [L,u,pack,c,w,liftC,AffineRowRankChart.pack,L₀]
  have hmapR : (R (I:=I) (J:=J) w).map (eval u)=R₀ := by
    ext i j
    simp [R,u,pack,b,w,liftB,AffineRowRankChart.pack,R₀]
  have hm11 : (D11 (I:=I) (J:=J) w).map (eval u)=A₁₁ := by
    ext i j
    simp [D11,u,pack]
  have hm12 : (D12 (I:=I) (J:=J) w).map (eval u)=A₁₂ := by
    ext i j
    simp [D12,u,pack]
  have hm21 : (D21 (I:=I) (J:=J) w).map (eval u)=A₂₁ := by
    ext i j
    simp [D21,u,pack]
  have hmH : (H (I:=I) (J:=J) w).map (eval u)=H₀ := by
    ext i j
    have he : u ∘ liftH w=v := rfl
    simpa only [H,Matrix.map_apply,eval_rename,he,w] using hH i j
  have hBentry (i : I) (j : Fin B.transpose.rank) : eval u (Bp w i j)=B₀ i j :=
    congrFun (congrFun hmapB i) j
  have hCentry (i : Fin C.rank) (j : J) : eval u (Cp w i j)=C₀ i j :=
    congrFun (congrFun hmapC i) j
  have hLentry (i : Out f) (j : Fin C.rank) : eval u (L w i j)=L₀ i j :=
    congrFun (congrFun hmapL i) j
  have hRentry (i : Fin B.transpose.rank) (j : Out e) : eval u (R w i j)=R₀ i j :=
    congrFun (congrFun hmapR i) j
  have h11 (i : Fin C.rank) (j : Fin B.transpose.rank) : eval u (D11 w i j)=A₁₁ i j :=
    congrFun (congrFun hm11 i) j
  have h12 (i : Fin C.rank) (j : Out e) : eval u (D12 w i j)=A₁₂ i j :=
    congrFun (congrFun hm12 i) j
  have h21 (i : Out f) (j : Fin B.transpose.rank) : eval u (D21 w i j)=A₂₁ i j :=
    congrFun (congrFun hm21 i) j
  have hHe (i : Out f) (j : Out e) : eval u (H w i j)=H₀ i j :=
    congrFun (congrFun hmH i) j
  have hBR (i : I) (j : Out e) : eval u (((Bp (I:=I) (J:=J) w) * (R (I:=I) (J:=J) w) : Matrix I (Out w.e) (MvPolynomial (Param I J w) ℂ)) i j)=(B₀*R₀) i j := by
    change eval u (∑ k : Fin B.transpose.rank,Bp w i k*R w k j)=
      ∑ k : Fin B.transpose.rank,B₀ i k*R₀ k j
    simp only [map_sum,map_mul,hBentry,hRentry]
  have hLC (i : Out f) (j : J) : eval u (((L (I:=I) (J:=J) w) * (Cp (I:=I) (J:=J) w) : Matrix (Out w.f) J (MvPolynomial (Param I J w) ℂ)) i j)=(L₀*C₀) i j := by
    change eval u (∑ k : Fin C.rank,L w i k*Cp w k j)=
      ∑ k : Fin C.rank,L₀ i k*C₀ k j
    simp only [map_sum,map_mul,hLentry,hCentry]
  have hm22 (i : Out f) (j : Out e) : eval u (D22 w i j)=A₂₂ i j := by
    change eval u (H w i j+(∑ k : Fin C.rank,L w i k*D12 w k j)+
      ∑ k : Fin B.transpose.rank,(D21 w i k-(∑ l : Fin C.rank,L w i l*D11 w l k))*R w k j)=_
    simp only [map_add,map_sub,map_sum,map_mul,hHe,hLentry,h12,h21,h11,hRentry]
    exact congrFun (congrFun (reconstruct_core L₀ R₀ A₁₁ A₁₂ A₂₁ A₂₂) i) j
  have hEval : (reordered (I:=I) (J:=J) w).map (eval u)=M.submatrix E F := by
    rw [hM]
    ext i j
    rcases i with i|i|i <;> rcases j with j|j|j
    · change eval u 0=0
      exact map_zero _
    · exact hBentry i j
    · exact hBR i j
    · exact hCentry i j
    · exact h11 i j
    · exact h12 i j
    · exact hLC i j
    · exact h21 i j
    · exact hm22 i j
  have hzU : z ≤ Fintype.card U-C.rank := by
    have H := H₀.rank_le_card_height
    rw [MultiRadialFiniteCover.outside_card] at H
    exact H
  have hzV : z ≤ Fintype.card V-B.transpose.rank := by
    have H := H₀.rank_le_card_width
    rw [MultiRadialFiniteCover.outside_card] at H
    exact H
  refine ⟨z,w,u,hRank,hzU,hzV,?_⟩
  intro i j
  change eval u (reordered w (E.symm i) (F.symm j))=M i j
  have H := congrFun (congrFun hEval (E.symm i)) (F.symm j)
  change eval u (reordered w (E.symm i) (F.symm j))=
      M (E (E.symm i)) (F (F.symm j)) at H
  simpa only [Equiv.apply_symm_apply] using H

theorem covers [Fintype I] [Fintype J] [Fintype U] [Fintype V]
    (B : Matrix I V ℂ) (C : Matrix U J ℂ) (D : Matrix U V ℂ) :
    ∃ (z : ℕ) (w : Pattern U V B.transpose.rank C.rank z)
      (u : Param I J w → ℂ),
      (fromBlocks (0 : Matrix I J ℂ) B C D).rank=B.rank+C.rank+z ∧
      ∀ i j,eval u (chart w i j)=(fromBlocks (0 : Matrix I J ℂ) B C D) i j := by
  obtain ⟨z,w,u,hr,_,_,hu⟩ := covers_bounded B C D
  exact ⟨z,w,u,hr,hu⟩


end ResearchVerification.Friedland.SquareH2.ZeroCornerCharts

end

-- ResearchVerification.Friedland.SquareH2.MarkedBlockCharts
section



/-! The marked square of an actual two-plane contraction is a
block diagonal matrix in its equal-slope fibers. The dimension of
its rank-c stratum is at most (2G-1)c when every fiber has size <=G.
Here we use the exact independent affine row-basis variables in
each block. No assumption that the whole marked matrix is generic
inside the carrier is required. -/

namespace ResearchVerification.Friedland.SquareH2.MarkedBlockCharts

open MvPolynomial Matrix
open scoped BigOperators Classical

variable {S : Type} {T : S → Type}

section Rank

variable [Fintype S] [∀ s,Fintype (T s)]

/-- Rank of the actual dependent block diagonal equals the sum
of the ranks. Construct actual left and right inverses for its
row factorizations, including the rank-zero blocks. -/
theorem rank_eq (M : ∀ s,Matrix (T s) (T s) ℂ) :
    (Matrix.blockDiagonal' M).rank=∑ s,(M s).rank := by
  classical
  choose e A B hfac hA hB using fun s => RowRankCharts.row_factor (M s)
  let C (s : S) : Matrix (T s) (Fin (M s).rank) ℂ := A s
  let D (s : S) : Matrix (Fin (M s).rank) (T s) ℂ := B s
  have hCD (s : S) : M s=C s*D s := by
    ext i j
    exact hfac s i j
  let L (s : S) : Matrix (Fin (M s).rank) (T s) ℂ :=
    fun i j => if j=e s i then 1 else 0
  have hLC (s : S) : L s*C s=1 := by
    ext i j
    change (∑ a : T s,(if a=e s i then (1:ℂ) else 0)*A s a j)=_
    rw [Finset.sum_eq_single (e s i)]
    · simpa only [if_true,one_mul,Matrix.one_apply] using hA s i j
    · intro a _ ha
      simp [ha]
    · simp
  have hD (s : S) : (D s).rank=Fintype.card (Fin (M s).rank) := by
    apply le_antisymm (D s).rank_le_card_height
    rw [Fintype.card_fin]
    have hh : (M s).rank=(C s*D s).rank := congrArg Matrix.rank (hCD s)
    exact hh.le.trans (Matrix.rank_mul_le_right _ _)
  choose R hDR using fun s => AffineRowRankChart.right_inverse (D s) (hD s)
  let C₀ := Matrix.blockDiagonal' C
  let D₀ := Matrix.blockDiagonal' D
  let L₀ := Matrix.blockDiagonal' L
  let R₀ := Matrix.blockDiagonal' R
  have hM : Matrix.blockDiagonal' M=C₀*D₀ := by
    rw [← Matrix.blockDiagonal'_mul]
    congr 1
    funext s
    exact hCD s
  have hL : L₀*C₀=1 := by
    rw [← Matrix.blockDiagonal'_mul]
    apply Matrix.ext
    rintro ⟨s,i⟩ ⟨t,j⟩
    by_cases hst : s=t
    · subst t
      rw [Matrix.blockDiagonal'_apply_eq]
      have hentry := congrFun (congrFun (hLC s) i) j
      simpa [Matrix.one_apply] using hentry
    · rw [Matrix.blockDiagonal'_apply_ne (fun b => L b*C b) i j hst]
      have hne : (⟨s,i⟩ : Σ b,Fin (M b).rank) ≠ ⟨t,j⟩ :=
        fun h => hst (congrArg Sigma.fst h)
      rw [Matrix.one_apply,if_neg hne]
  have hR : D₀*R₀=1 := by
    rw [← Matrix.blockDiagonal'_mul]
    apply Matrix.ext
    rintro ⟨s,i⟩ ⟨t,j⟩
    by_cases hst : s=t
    · subst t
      rw [Matrix.blockDiagonal'_apply_eq]
      change (D s*R s) i j =
        (1 : Matrix (Σ b,Fin (M b).rank) (Σ b,Fin (M b).rank) ℂ) ⟨s,i⟩ ⟨s,j⟩
      rw [hDR s]
      by_cases hij : i=j
      · subst j
        simp
      · have hne : (⟨s,i⟩ : Σ b,Fin (M b).rank) ≠ ⟨s,j⟩ := by
          intro H
          exact hij (Sigma.mk.inj_iff.mp H).2.eq
        simp [hij,hne]
    · rw [Matrix.blockDiagonal'_apply_ne (fun b => D b*R b) i j hst]
      have hne : (⟨s,i⟩ : Σ b,Fin (M b).rank) ≠ ⟨t,j⟩ :=
        fun h => hst (congrArg Sigma.fst h)
      rw [Matrix.one_apply,if_neg hne]
  have hI : L₀*(Matrix.blockDiagonal' M)*R₀=1 := by
    rw [hM,← Matrix.mul_assoc L₀ C₀ D₀,hL,Matrix.one_mul,hR]
  apply le_antisymm
  · have H := (Matrix.rank_mul_le_left C₀ D₀).trans C₀.rank_le_card_width
    rw [← hM,Fintype.card_sigma] at H
    simpa only [Fintype.card_fin] using H
  · have H := (Matrix.rank_mul_le_left (L₀*Matrix.blockDiagonal' M) R₀).trans
      (Matrix.rank_mul_le_right L₀ (Matrix.blockDiagonal' M))
    rw [hI,Matrix.rank_one,Fintype.card_sigma] at H
    simpa only [Fintype.card_fin] using H

end Rank

abbrev Pattern (h : S → ℕ) := ∀ s,Fin (h s) ↪ T s

abbrev Param {h : S → ℕ} (e : Pattern (T:=T) h) :=
  Σ s,AffineRowRankChart.Param (J:=T s) (e s)

noncomputable def localChart {h : S → ℕ} (e : Pattern (T:=T) h)
    (s : S) : Matrix (T s) (T s) (MvPolynomial (Param e) ℂ) :=
  fun i j => rename (Sigma.mk s) (AffineRowRankChart.chart (e s) i j)

noncomputable def chart {h : S → ℕ} (e : Pattern (T:=T) h) :
    Matrix (Σ s,T s) (Σ s,T s) (MvPolynomial (Param e) ℂ) :=
  Matrix.blockDiagonal' (localChart e)

theorem chart_diag {h : S → ℕ} (e : Pattern (T:=T) h) (s : S) (i j : T s) :
    chart e ⟨s,i⟩ ⟨s,j⟩=rename (Sigma.mk s) (AffineRowRankChart.chart (e s) i j) := by
  classical
  exact Matrix.blockDiagonal'_apply_eq (localChart e) s i j

theorem chart_off {h : S → ℕ} (e : Pattern (T:=T) h)
    (s t : S) (i : T s) (j : T t) (hne : s ≠ t) :
    chart e ⟨s,i⟩ ⟨t,j⟩=0 := by
  classical
  exact Matrix.blockDiagonal'_apply_ne (localChart e) i j hne

/-- Cover the actual marked matrix, with its actual block ranks. -/
theorem covers [Fintype S] [∀ s,Fintype (T s)]
    (M : ∀ s,Matrix (T s) (T s) ℂ) :
    ∃ (e : Pattern (T:=T) (fun s => (M s).rank)) (u : Param e → ℂ),
      ∀ i j,eval u (chart e i j)=Matrix.blockDiagonal' M i j := by
  classical
  choose e x hx using fun s => AffineRowRankChart.covers (M s)
  let u : Param e → ℂ := fun a => x a.1 a.2
  refine ⟨e,u,?_⟩
  rintro ⟨s,i⟩ ⟨t,j⟩
  by_cases h : s=t
  · subst t
    rw [chart_diag,Matrix.blockDiagonal'_apply_eq,eval_rename]
    exact hx s i j
  · rw [chart_off e s t i j h,map_zero,Matrix.blockDiagonal'_apply_ne _ _ _ h]

/-- The actual block ranks give the sharp coarse carrier bound,
with no division by zero when a slope group is empty. -/
theorem card_bound [Fintype S] [∀ s,Fintype (T s)]
    {h : S → ℕ} (e : Pattern (T:=T) h) (G : ℕ)
    (hG : ∀ s,Fintype.card (T s) ≤ G) :
    Nat.card (Param e) ≤ (2*G-1)*(∑ s,h s) := by
  classical
  have he (s : S) : h s ≤ Fintype.card (T s) := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective (e s) (e s).injective
  have hcard (s : S) :
      Nat.card (AffineRowRankChart.Param (J:=T s) (e s)) ≤ (2*G-1)*h s := by
    rw [AffineRowRankChart.card_param]
    by_cases hz : h s=0
    · simp [hz]
    · have H : Fintype.card (T s)+Fintype.card (T s)-h s ≤ 2*G-1 := by
        have h₁ := hG s
        omega
      rw [mul_comm (2*G-1)]
      exact Nat.mul_le_mul_left _ H
  rw [Nat.card_sigma]
  calc
    _ ≤ ∑ s,(2*G-1)*h s := Finset.sum_le_sum (fun s _ => hcard s)
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- In the normalized own conormal, every scalar contraction
vanishes between different slopes and on the marked diagonal. -/
theorem different_slope_zero {I U : Type} (t : I → ℂ)
    (F : PairOwnConormal.Tensor I U)
    (hF : PairOwnConormal.Conditions t F) (a : Fin 2 → ℂ)
    (i j : I) (hij : t i ≠ t j) :
    (∑ l,a l*F (l,.inl i,.inl j))=0 := by
  have h1 : (t i-t j)*F (1,.inl i,.inl j)=0 := by
    linear_combination hF.2.1 i (.inl j)-hF.2.2 (.inl i) j
  have hz : F (1,.inl i,.inl j)=0 :=
    (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hij)
  have h0 := hF.2.1 i (.inl j)
  rw [hz,mul_zero,add_zero] at h0
  simp [Fin.sum_univ_two,hz,h0]

theorem marked_diagonal_zero {I U : Type} (t : I → ℂ)
    (F : PairOwnConormal.Tensor I U)
    (hF : PairOwnConormal.Conditions t F) (a : Fin 2 → ℂ) (i : I) :
    (∑ l,a l*F (l,.inl i,.inl i))=0 := by
  simp [hF.1]


end ResearchVerification.Friedland.SquareH2.MarkedBlockCharts

end

-- ResearchVerification.Friedland.SquareH2.MarkedSchurReconstruction
section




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
    · simp [clearedBlocks]
    · intro x y
      exact map_add (eval v) x y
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
    · rw [Matrix.adjugate_smul,Fintype.card_fin]
      have hp : s*(s^(c-1))*s=s^(c+1) := by
        calc
          _ = s^(1+(c-1)+1) := by simp only [pow_add,pow_one]
          _ = _ := by congr 1; omega
      have hleft : (s • d)*(s^(c-1) • a.adjugate) =
          (s*s^(c-1)) • (d*a.adjugate) := by
        simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
        rw [mul_comm (s^(c-1)) s]
      calc
        _ = ((s*s^(c-1)) • (d*a.adjugate))*(s • b) := by rw [hleft]
        _ = (s*s^(c-1)*s) • (d*a.adjugate*b) := by
          simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
          congr 1
          ring
        _ = _ := by rw [hp]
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
  have hM : M.submatrix (SelectedSchurPivot.splitMarked (V:=U) r)
      (SelectedSchurPivot.splitMarked (V:=U) e)=fromBlocks a b d (Dof M r e) :=
    reindex_eq M r e
  rw [eval_numerator,hQ,hX,hY,hZ]
  change (clearedBlocks a b d (residual M r e)).submatrix
    (SelectedSchurPivot.splitMarked (V:=U) r).symm
    (SelectedSchurPivot.splitMarked (V:=U) e).symm = _
  unfold clearedBlocks
  rw [hblocks,← hM]
  ext i j
  change a.det * M
    ((SelectedSchurPivot.splitMarked (V:=U) r)
      ((SelectedSchurPivot.splitMarked (V:=U) r).symm i))
    ((SelectedSchurPivot.splitMarked (V:=U) e)
      ((SelectedSchurPivot.splitMarked (V:=U) e).symm j)) =
    a.det*M i j
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]

end Polynomial


end ResearchVerification.Friedland.SquareH2.MarkedSchurReconstruction

end

-- ResearchVerification.Friedland.SquareH2.StructuredChartScaling
section



/-! Degree-one evaluation scaling of the affine structured rank
charts. Basis-coordinate coefficients are dimensionless and remain
fixed. Only actual basis entries and genuine core entries scale.
This is the necessary homogeneous-coordinate argument before
one parameter can be fixed to 1. -/

namespace ResearchVerification.Friedland.SquareH2.StructuredChartScaling

open Matrix MvPolynomial
open NormalizedChartExclusion
open scoped BigOperators Matrix Classical

variable {I J U V S : Type} {T : S → Type} {h x y z : ℕ}

def rowWeight (e : Fin h ↪ I) :
    AffineRowRankChart.Param (J:=J) e → Bool :=
  Sum.elim (fun _ => false) (fun _ => true)

theorem first_scale (e : Fin h ↪ I) (u : AffineRowRankChart.Param (J:=J) e → ℂ)
    (a : ℂ) (i : I) (l : Fin h) :
    eval (rescale (rowWeight e) a u) (AffineRowRankChart.first e i l)=
      eval u (AffineRowRankChart.first e i l) := by
  classical
  by_cases hi : i ∈ Set.range e
  · simp [AffineRowRankChart.first,hi]
  · simp [AffineRowRankChart.first,hi,rescale,rowWeight]

theorem second_scale (e : Fin h ↪ I) (u : AffineRowRankChart.Param (J:=J) e → ℂ)
    (a : ℂ) (l : Fin h) (j : J) :
    eval (rescale (rowWeight e) a u) (AffineRowRankChart.second e l j)=
      a*eval u (AffineRowRankChart.second e l j) := by
  simp [AffineRowRankChart.second,rescale,rowWeight]

theorem row_scale (e : Fin h ↪ I) (u : AffineRowRankChart.Param (J:=J) e → ℂ)
    (a : ℂ) (i : I) (j : J) :
    eval (rescale (rowWeight e) a u) (AffineRowRankChart.chart e i j)=
      a*eval u (AffineRowRankChart.chart e i j) := by
  simp only [AffineRowRankChart.chart,map_sum,map_mul,first_scale,second_scale,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

def markedWeight {d : S → ℕ} (e : MarkedBlockCharts.Pattern (T:=T) d) :
    MarkedBlockCharts.Param e → Bool :=
  fun a => rowWeight (e a.1) a.2

theorem marked_scale {d : S → ℕ} (e : MarkedBlockCharts.Pattern (T:=T) d)
    (u : MarkedBlockCharts.Param e → ℂ) (a : ℂ) :
    (MarkedBlockCharts.chart e).map (eval (rescale (markedWeight e) a u))=
      a • (MarkedBlockCharts.chart e).map (eval u) := by
  classical
  ext i j
  rcases i with ⟨s,i⟩
  rcases j with ⟨t,j⟩
  by_cases he : s=t
  · subst t
    simp only [Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,
      MarkedBlockCharts.chart_diag,eval_rename]
    let emb : AffineRowRankChart.Param (J:=T s) (e s) → MarkedBlockCharts.Param e :=
      fun q => ⟨s,q⟩
    change eval (rescale (markedWeight e) a u ∘ emb) (AffineRowRankChart.chart (e s) i j)=
      a*eval (u ∘ emb) (AffineRowRankChart.chart (e s) i j)
    have H : rescale (markedWeight e) a u ∘ emb=
        rescale (rowWeight (J:=T s) (e s)) a (u ∘ emb) := by
      funext q
      rfl
    rw [H]
    exact row_scale (e s) (u ∘ emb) a i j
  · simp [MarkedBlockCharts.chart_off e s t i j he]

open ZeroCornerCharts in
def zeroWeight (w : Pattern U V x y z) : Param I J w → Bool :=
  Sum.elim (rowWeight w.e) (Sum.elim (rowWeight w.f)
    (Sum.elim (fun _ => true) (rowWeight w.h)))

set_option maxHeartbeats 2500000 in
open ZeroCornerCharts in
theorem zero_scale (w : Pattern U V x y z) (u : Param I J w → ℂ) (a : ℂ) :
    (chart w).map (eval (rescale (zeroWeight w) a u))=
      a • (chart w).map (eval u) := by
  classical
  let v := rescale (zeroWeight w) a u
  have hB : (Bp (I:=I) (J:=J) w).map (eval v)=a • (Bp w).map (eval u) := by
    ext i j
    simp only [Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,Bp,eval_rename]
    change eval (rescale (rowWeight w.e) a (u ∘ liftB w))
      (AffineRowRankChart.second w.e j i)=_
    exact second_scale w.e (u ∘ liftB w) a j i
  have hC : (Cp (I:=I) (J:=J) w).map (eval v)=a • (Cp w).map (eval u) := by
    ext i j
    simp only [Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,Cp,eval_rename]
    change eval (rescale (rowWeight w.f) a (u ∘ liftC w))
      (AffineRowRankChart.second w.f i j)=_
    exact second_scale w.f (u ∘ liftC w) a i j
  have hR : (ZeroCornerCharts.R (I:=I) (J:=J) w).map (eval v)=
      (ZeroCornerCharts.R w).map (eval u) := by
    ext i j
    simp [ZeroCornerCharts.R,v,rescale,zeroWeight,liftB,rowWeight]
  have hL : (L (I:=I) (J:=J) w).map (eval v)=(L w).map (eval u) := by
    ext i j
    simp [L,v,rescale,zeroWeight,liftC,rowWeight]
  have h11 : (D11 (I:=I) (J:=J) w).map (eval v)=a • (D11 w).map (eval u) := by
    ext i j
    simp [D11,v,rescale,zeroWeight]
  have h12 : (D12 (I:=I) (J:=J) w).map (eval v)=a • (D12 w).map (eval u) := by
    ext i j
    simp [D12,v,rescale,zeroWeight]
  have h21 : (D21 (I:=I) (J:=J) w).map (eval v)=a • (D21 w).map (eval u) := by
    ext i j
    simp [D21,v,rescale,zeroWeight]
  have hH : (H (I:=I) (J:=J) w).map (eval v)=a • (H w).map (eval u) := by
    ext i j
    simp only [Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,H,eval_rename]
    change eval (rescale (rowWeight w.h) a (u ∘ liftH w))
      (AffineRowRankChart.chart w.h i j)=_
    exact row_scale w.h (u ∘ liftH w) a i j
  have hBe (i : I) (j : Fin x) : eval v (Bp w i j)=a*eval u (Bp w i j) :=
    congrFun (congrFun hB i) j
  have hCe (i : Fin y) (j : J) : eval v (Cp w i j)=a*eval u (Cp w i j) :=
    congrFun (congrFun hC i) j
  have hRe (i : Fin x) (j : Out w.e) :
      eval v (ZeroCornerCharts.R w i j)=eval u (ZeroCornerCharts.R w i j) :=
    congrFun (congrFun hR i) j
  have hLe (i : Out w.f) (j : Fin y) : eval v (L w i j)=eval u (L w i j) :=
    congrFun (congrFun hL i) j
  have h11e (i : Fin y) (j : Fin x) : eval v (D11 w i j)=a*eval u (D11 w i j) :=
    congrFun (congrFun h11 i) j
  have h12e (i : Fin y) (j : Out w.e) : eval v (D12 w i j)=a*eval u (D12 w i j) :=
    congrFun (congrFun h12 i) j
  have h21e (i : Out w.f) (j : Fin x) : eval v (D21 w i j)=a*eval u (D21 w i j) :=
    congrFun (congrFun h21 i) j
  have hHe (i : Out w.f) (j : Out w.e) : eval v (H w i j)=a*eval u (H w i j) :=
    congrFun (congrFun hH i) j
  have h12sum (i : Out w.f) (j : Out w.e) :
      (∑ k : Fin y,eval v (L w i k)*eval v (D12 w k j))=
        a*(∑ k : Fin y,eval u (L w i k)*eval u (D12 w k j)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [hLe,h12e]
    ring
  have h11sum (i : Out w.f) (j : Fin x) :
      (∑ k : Fin y,eval v (L w i k)*eval v (D11 w k j))=
        a*(∑ k : Fin y,eval u (L w i k)*eval u (D11 w k j)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [hLe,h11e]
    ring
  have hRsum (i : Out w.f) (j : Out w.e) :
      (∑ k : Fin x,(eval v (D21 w i k)-(∑ l : Fin y,eval v (L w i l)*eval v (D11 w l k)))*
        eval v (ZeroCornerCharts.R w k j))=
        a*(∑ k : Fin x,(eval u (D21 w i k)-(∑ l : Fin y,eval u (L w i l)*eval u (D11 w l k)))*
          eval u (ZeroCornerCharts.R w k j)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [h21e,h11sum,hRe]
    ring
  have h22 (i : Out w.f) (j : Out w.e) : eval v (D22 w i j)=a*eval u (D22 w i j) := by
    change eval v (H w i j+(∑ k : Fin y,L w i k*D12 w k j)+
      ∑ k : Fin x,(D21 w i k-(∑ l : Fin y,L w i l*D11 w l k))*ZeroCornerCharts.R w k j)=
      a*eval u (H w i j+(∑ k : Fin y,L w i k*D12 w k j)+
      ∑ k : Fin x,(D21 w i k-(∑ l : Fin y,L w i l*D11 w l k))*ZeroCornerCharts.R w k j)
    simp only [map_add,map_sub,map_sum,map_mul,hHe,h12sum,hRsum]
    ring
  have hBR (i : I) (j : Out w.e) :
      eval v (((Bp (I:=I) (J:=J) w)*ZeroCornerCharts.R (I:=I) (J:=J) w : Matrix I (Out w.e) (MvPolynomial (Param I J w) ℂ)) i j)=
        a*eval u (((Bp (I:=I) (J:=J) w)*ZeroCornerCharts.R (I:=I) (J:=J) w : Matrix I (Out w.e) (MvPolynomial (Param I J w) ℂ)) i j) := by
    change eval v (∑ k : Fin x,Bp w i k*ZeroCornerCharts.R w k j)=
      a*eval u (∑ k : Fin x,Bp w i k*ZeroCornerCharts.R w k j)
    simp only [map_sum,map_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [hBe,hRe]
    ring
  have hLC (i : Out w.f) (j : J) :
      eval v (((L (I:=I) (J:=J) w)*Cp (I:=I) (J:=J) w : Matrix (Out w.f) J (MvPolynomial (Param I J w) ℂ)) i j)=
        a*eval u (((L (I:=I) (J:=J) w)*Cp (I:=I) (J:=J) w : Matrix (Out w.f) J (MvPolynomial (Param I J w) ℂ)) i j) := by
    change eval v (∑ k : Fin y,L w i k*Cp w k j)=
      a*eval u (∑ k : Fin y,L w i k*Cp w k j)
    simp only [map_sum,map_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [hLe,hCe]
    ring
  have hfull (i : I ⊕ (Fin y ⊕ Out w.f)) (j : J ⊕ (Fin x ⊕ Out w.e)) :
      eval v (reordered w i j)=a*eval u (reordered w i j) := by
    rcases i with i|i|i <;> rcases j with j|j|j
    · change eval v 0=a*eval u 0
      simp
    · exact hBe i j
    · exact hBR i j
    · exact hCe i j
    · exact h11e i j
    · exact h12e i j
    · exact hLC i j
    · exact h21e i j
    · exact h22 i j
  ext i j
  exact hfull (((Equiv.refl I).sumCongr (SelectedSchurPivot.split w.f).symm) i)
    (((Equiv.refl J).sumCongr (SelectedSchurPivot.split w.e).symm) j)


end ResearchVerification.Friedland.SquareH2.StructuredChartScaling

end

-- ResearchVerification.Friedland.SquareH2.StructuredMinrankCover
section



/-! Complete finite-cover candidate for the structured scalar
minrank gate of the square pair proof. The marked square is block
diagonal on the actual slope groups. A rank-size marked pivot
leaves a zero marked corner in its Schur complement, and only
two genuine adjoining rectangles are additional variables.

All charts represent a nonzero scalar multiple of the original
matrix after clearing the actual determinant. Weighted scaling
normalizes one true parameter to one; thus an external count equal
to the affine stratum bound is sufficient. -/

namespace ResearchVerification.Friedland.SquareH2.StructuredMinrankCover

open Matrix MvPolynomial
open scoped BigOperators Classical

variable {S U : Type} {T : S → Type} [Fintype S]
variable {H : ℕ}

abbrev Marked (T : S → Type) := Σ s,T s
abbrev Axis (T : S → Type) (U : Type) := Marked T ⊕ U

def pivotSize (d : S → Fin (H+1)) : ℕ := ∑ s,(d s).val

abbrev CorePattern (U : Type) (H : ℕ) :=
  Σ x : Fin (H+1),Σ y : Fin (H+1),Σ z : Fin (H+1),
    ZeroCornerCharts.Pattern U U x.val y.val z.val

abbrev Pattern (T : S → Type) (U : Type) (H : ℕ) :=
  Σ d : S → Fin (H+1),
    Σ _a : MarkedBlockCharts.Pattern (T:=T) (fun s => (d s).val),
      (Fin (pivotSize d) ↪ Marked T) ×
      ((Fin (pivotSize d) ↪ Marked T) × CorePattern U H)

abbrev c (w : Pattern T U H) := pivotSize w.1
abbrev mr (w : Pattern T U H) := w.2.2.1
abbrev mc (w : Pattern T U H) := w.2.2.2.1
abbrev core (w : Pattern T U H) := w.2.2.2.2
abbrev xrank (w : Pattern T U H) := (core w).1.val
abbrev yrank (w : Pattern T U H) := (core w).2.1.val
abbrev zrank (w : Pattern T U H) := (core w).2.2.1.val
abbrev localPattern (w : Pattern T U H) := (core w).2.2.2
abbrev MP (w : Pattern T U H) := MarkedBlockCharts.Param w.2.1
abbrev ZP (w : Pattern T U H) :=
  ZeroCornerCharts.Param (KernelPivotChart.Outside (mr w))
    (KernelPivotChart.Outside (mc w)) (localPattern w)

abbrev Param (w : Pattern T U H) :=
  MP w ⊕ ((Fin (c w) × U) ⊕ ((U × Fin (c w)) ⊕ ZP w))

instance coreFinite [Finite U] (x y z : ℕ) :
    Finite (ZeroCornerCharts.Pattern U U x y z) := by
  classical
  let f (w : ZeroCornerCharts.Pattern U U x y z) :
      (Fin x ↪ U) × (Σ b : Fin y ↪ U,Fin z ↪ KernelPivotChart.Outside b) :=
    (w.e,⟨w.f,w.h⟩)
  apply Finite.of_injective f
  intro a b he
  cases a
  cases b
  simp only [f,Prod.mk.injEq,Sigma.mk.injEq] at he
  aesop

noncomputable instance [∀ s,Fintype (T s)] [Fintype U] :
    Fintype (Pattern T U H) := Fintype.ofFinite _

noncomputable instance [∀ s,Fintype (T s)] [Fintype U]
    (w : Pattern T U H) : Fintype (Param w) := Fintype.ofFinite _

def markedLift (w : Pattern T U H) : MP w → Param w := Sum.inl
def residualLift (w : Pattern T U H) : ZP w → Param w :=
  fun a => .inr (.inr (.inr a))

noncomputable def Q (w : Pattern T U H) :
    Matrix (Marked T) (Marked T) (MvPolynomial (Param w) ℂ) :=
  fun i j => rename (markedLift w) (MarkedBlockCharts.chart w.2.1 i j)

noncomputable def Xrect (w : Pattern T U H) :
    Matrix (Fin (c w)) U (MvPolynomial (Param w) ℂ) :=
  fun i j => X (.inr (.inl (i,j)))

noncomputable def Yrect (w : Pattern T U H) :
    Matrix U (Fin (c w)) (MvPolynomial (Param w) ℂ) :=
  fun i j => X (.inr (.inr (.inl (i,j))))

noncomputable def Z (w : Pattern T U H) :
    Matrix (KernelPivotChart.Outside (mr w) ⊕ U)
      (KernelPivotChart.Outside (mc w) ⊕ U) (MvPolynomial (Param w) ℂ) :=
  fun i j => rename (residualLift w) (ZeroCornerCharts.chart (localPattern w) i j)

noncomputable def chart (w : Pattern T U H) :
    Matrix (Axis T U) (Axis T U) (MvPolynomial (Param w) ℂ) :=
  MarkedSchurReconstruction.numerator (Q w) (mr w) (mc w)
    (Xrect w) (Yrect w) (Z w)

def weight (w : Pattern T U H) : Param w → Bool :=
  Sum.elim (StructuredChartScaling.markedWeight w.2.1)
    (Sum.elim (fun _ => true) (Sum.elim (fun _ => true)
      (StructuredChartScaling.zeroWeight (localPattern w))))

theorem scale (w : Pattern T U H) (v : Param w → ℂ) (a : ℂ) :
    (chart w).map (eval (NormalizedChartExclusion.rescale (weight w) a v))=
      a^(c w+1) • (chart w).map (eval v) := by
  apply MarkedSchurReconstruction.numerator_scale
  · ext i j
    simp only [Q,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,eval_rename]
    have H := StructuredChartScaling.marked_scale w.2.1 (v ∘ markedLift w) a
    exact congrFun (congrFun H i) j
  · ext i j
    simp [Xrect,NormalizedChartExclusion.rescale,weight]
  · ext i j
    simp [Yrect,NormalizedChartExclusion.rescale,weight]
  · ext i j
    simp only [Z,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,eval_rename]
    have H := StructuredChartScaling.zero_scale (localPattern w) (v ∘ residualLift w) a
    exact congrFun (congrFun H i) j

def carrier (M : Matrix (Axis T U) (Axis T U) ℂ) : Prop :=
  (∀ (i j : Marked T),i.1 ≠ j.1 → M (.inl i) (.inl j)=0) ∧
    (∀ i : Marked T,M (.inl i) (.inl i)=0)

omit [Fintype S] in
theorem marked_zero_of_singleton [∀ s,Fintype (T s)]
    (M : Matrix (Axis T U) (Axis T U) ℂ) (hM : carrier M)
    (hG : ∀ s,Fintype.card (T s) ≤ 1) :
    MarkedSchurReconstruction.marked M=0 := by
  classical
  ext i j
  rcases i with ⟨s,i⟩
  rcases j with ⟨t,j⟩
  by_cases he : s=t
  · subst t
    have hj : i=j := Fintype.card_le_one_iff.mp (hG s) i j
    subst j
    exact hM.2 ⟨s,i⟩
  · exact hM.1 ⟨s,i⟩ ⟨t,j⟩ he

def cost (k u G c x y z : ℕ) : ℕ :=
  (2*G-1)*c+2*c*u+
    x*(k-c+u-x)+y*(k-c+u-y)+
    (y*x+y*(u-x)+(u-y)*x)+z*((u-y)+(u-x)-z)

/-- No original parameter is counted twice. The rank of the
marked square is represented by the actual sum c. -/
theorem card_le [∀ s,Fintype (T s)] [Fintype U]
    (w : Pattern T U H) (G : ℕ)
    (hG : ∀ s,Fintype.card (T s) ≤ G) :
    Nat.card (Param w) ≤ cost (Fintype.card (Marked T)) (Fintype.card U)
      G (c w) (xrank w) (yrank w) (zrank w) := by
  classical
  have hM := MarkedBlockCharts.card_bound w.2.1 G hG
  have hZ := ZeroCornerCharts.card_param
    (I:=KernelPivotChart.Outside (mr w)) (J:=KernelPivotChart.Outside (mc w))
    (localPattern w)
  -- Normalize the instance-sensitive Fintype counts through Nat.card.
  have hR : Nat.card (KernelPivotChart.Outside (mr w)) =
      Nat.card (Marked T)-c w := by
    simpa only [← Nat.card_eq_fintype_card] using
      (MultiRadialFiniteCover.outside_card (mr w))
  have hC : Nat.card (KernelPivotChart.Outside (mc w)) =
      Nat.card (Marked T)-c w := by
    simpa only [← Nat.card_eq_fintype_card] using
      (MultiRadialFiniteCover.outside_card (mc w))
  have hMU : Nat.card (Marked T)=Fintype.card (Marked T) := Nat.card_eq_fintype_card
  have hUU : Nat.card U=Fintype.card U := Nat.card_eq_fintype_card
  simp only [← Nat.card_eq_fintype_card] at hZ
  rw [hR,hC,hMU,hUU] at hZ
  change Nat.card (MP w) ≤ (2*G-1)*c w at hM
  change Nat.card (ZP w)=_ at hZ
  have hP : Nat.card (Param w)=Nat.card (MP w)+
      (c w*Nat.card U+(Nat.card U*c w+Nat.card (ZP w))) := by
    change Nat.card (MP w ⊕ ((Fin (c w) × U) ⊕
      ((U × Fin (c w)) ⊕ ZP w)))=_
    simp only [Nat.card_sum,Nat.card_prod,Nat.card_fin]
  have hsum : Fintype.card U+(Fintype.card (Marked T)-c w)=
      Fintype.card (Marked T)-c w+Fintype.card U := Nat.add_comm _ _
  have hZ' : Nat.card (ZP w) =
      xrank w*(Fintype.card (Marked T)-c w+Fintype.card U-xrank w)+
      yrank w*(Fintype.card (Marked T)-c w+Fintype.card U-yrank w)+
      (yrank w*xrank w+yrank w*(Fintype.card U-xrank w)+
        (Fintype.card U-yrank w)*xrank w)+
      zrank w*((Fintype.card U-yrank w)+(Fintype.card U-xrank w)-zrank w) := by
    change Nat.card (ZP w)=_ at hZ
    simpa only [hsum] using hZ
  have hP' : Nat.card (Param w)=Nat.card (MP w)+
      (c w*Fintype.card U+(Fintype.card U*c w+Nat.card (ZP w))) := by
    simpa only [hUU] using hP
  calc
    Nat.card (Param w) = Nat.card (MP w)+
        (c w*Fintype.card U+(Fintype.card U*c w+Nat.card (ZP w))) := hP'
    _ ≤ (2*G-1)*c w+
        (c w*Fintype.card U+(Fintype.card U*c w+Nat.card (ZP w))) :=
      Nat.add_le_add_right hM _
    _ = cost (Fintype.card (Marked T)) (Fintype.card U)
        G (c w) (xrank w) (yrank w) (zrank w) := by
      rw [hZ']
      unfold cost
      ring

set_option maxHeartbeats 4000000 in
/-- Reconstruct from already selected charts. Keeping the pattern abstract
avoids unfolding concrete rank choices while checking the four evaluated
matrices. The four premises refer to the actual marked and residual blocks. -/
private theorem recover_of_charts [∀ s,Fintype (T s)] [Fintype U]
    (w : Pattern T U H) (M : Matrix (Axis T U) (Axis T U) ℂ)
    (vm : MP w → ℂ) (vz : ZP w → ℂ)
    (hm : ∀ i j,eval vm (MarkedBlockCharts.chart w.2.1 i j)=
      MarkedSchurReconstruction.marked M i j)
    (hz : ∀ i j,eval vz (ZeroCornerCharts.chart (localPattern w) i j)=
      MarkedSchurReconstruction.residual M (mr w) (mc w) i j)
    (hd : ((MarkedSchurReconstruction.marked M).submatrix (mr w) (mc w)).det ≠ 0) :
    ∃ v : Param w → ℂ,
      (chart w).map (eval v)=
        ((MarkedSchurReconstruction.marked M).submatrix (mr w) (mc w)).det • M := by
  classical
  let v : Param w → ℂ := Sum.elim vm
    (Sum.elim (fun a => MarkedSchurReconstruction.Xof M (mr w) a.1 a.2)
      (Sum.elim (fun a => MarkedSchurReconstruction.Yof M (mc w) a.1 a.2) vz))
  have hvM : v ∘ markedLift w=vm := rfl
  have hvZ : v ∘ residualLift w=vz := rfl
  have hQ : (Q w).map (eval v)=MarkedSchurReconstruction.marked M := by
    ext i j
    change eval v (rename (markedLift w) (MarkedBlockCharts.chart w.2.1 i j))=_
    rw [eval_rename,hvM]
    exact hm i j
  have hX : (Xrect w).map (eval v)=MarkedSchurReconstruction.Xof M (mr w) := by
    ext i j
    change eval v (X (.inr (.inl (i,j))))=v (.inr (.inl (i,j)))
    exact eval_X _
  have hY : (Yrect w).map (eval v)=MarkedSchurReconstruction.Yof M (mc w) := by
    ext i j
    change eval v (X (.inr (.inr (.inl (i,j)))))=v (.inr (.inr (.inl (i,j))))
    exact eval_X _
  have hZ : (Z w).map (eval v)=MarkedSchurReconstruction.residual M (mr w) (mc w) := by
    ext i j
    change eval v (rename (residualLift w) (ZeroCornerCharts.chart (localPattern w) i j))=_
    rw [eval_rename,hvZ]
    exact hz i j
  exact ⟨v,MarkedSchurReconstruction.recovers (Q w) (mr w) (mc w)
    (Xrect w) (Yrect w) (Z w) v M hQ hX hY hZ hd⟩

/-! The desktop verifier hit its heartbeat budget while checking the
monolithic dependent chart witness. Separate actual marked data, abstract
zero-corner data, and reconstruction into opaque theorem boundaries. -/

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem marked_data [∀ s,Fintype (T s)] [Fintype U]
    (M : Matrix (Axis T U) (Axis T U) ℂ) (hM : carrier M) (hr : M.rank ≤ H) :
    ∃ (d : S → Fin (H+1))
      (em : MarkedBlockCharts.Pattern (T:=T) (fun s => (d s).val))
      (vm : MarkedBlockCharts.Param em → ℂ)
      (r e : Fin (pivotSize d) ↪ Marked T),
      (MarkedSchurReconstruction.marked M).rank=pivotSize d ∧
      ((MarkedSchurReconstruction.marked M).submatrix r e).det ≠ 0 ∧
      ∀ i j,eval vm (MarkedBlockCharts.chart em i j)=
        MarkedSchurReconstruction.marked M i j := by
  classical
  let A := MarkedSchurReconstruction.marked M
  let As (s : S) : Matrix (T s) (T s) ℂ := A.submatrix (Sigma.mk s) (Sigma.mk s)
  have hA : A=Matrix.blockDiagonal' As := by
    ext i j
    rcases i with ⟨s,i⟩
    rcases j with ⟨t,j⟩
    by_cases he : s=t
    · subst t
      rw [Matrix.blockDiagonal'_apply_eq]
      rfl
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ he]
      exact hM.1 ⟨s,i⟩ ⟨t,j⟩ he
  have hRankA : A.rank ≤ M.rank := Matrix.rank_submatrix_le _ _ _
  let d (s : S) : Fin (H+1) :=
    ⟨(As s).rank,Nat.lt_succ_of_le
      ((Matrix.rank_submatrix_le A (Sigma.mk s) (Sigma.mk s)).trans (hRankA.trans hr))⟩
  have hc : A.rank=pivotSize d := by
    rw [hA,MarkedBlockCharts.rank_eq]
    rfl
  obtain ⟨em,vm,hm⟩ := MarkedBlockCharts.covers As
  obtain ⟨r,e,hd⟩ := RankPivotSelection.exists_minor A (pivotSize d) hc.ge
  refine ⟨d,em,vm,r,e,hc,hd,?_⟩
  intro i j
  exact (hm i j).trans (congrFun (congrFun hA i) j).symm

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem core_data {I J : Type} [Fintype I] [Fintype J] [Fintype U]
    (p : ℕ) (B : Matrix I U ℂ) (C : Matrix U J ℂ) (E : Matrix U U ℂ)
    (hcap : p+(Matrix.fromBlocks (0 : Matrix I J ℂ) B C E).rank ≤ H) :
    ∃ (q : CorePattern U H)
      (vz : ZeroCornerCharts.Param I J q.2.2.2 → ℂ),
      p+q.1.val+q.2.1.val+q.2.2.1.val=
        p+(Matrix.fromBlocks (0 : Matrix I J ℂ) B C E).rank ∧
      q.1.val ≤ Fintype.card I ∧ q.1.val ≤ Fintype.card U ∧
      q.2.1.val ≤ Fintype.card J ∧ q.2.1.val ≤ Fintype.card U ∧
      q.2.2.1.val ≤ Fintype.card U-q.1.val ∧
      q.2.2.1.val ≤ Fintype.card U-q.2.1.val ∧
      ∀ i j,eval vz (ZeroCornerCharts.chart q.2.2.2 i j)=
        (Matrix.fromBlocks (0 : Matrix I J ℂ) B C E) i j := by
  classical
  obtain ⟨z,wz,vz,hrz,hzu,hzv,hvz⟩ := ZeroCornerCharts.covers_bounded B C E
  have hx : B.transpose.rank=B.rank := Matrix.rank_transpose _
  have hsum : p+B.transpose.rank+C.rank+z=
      p+(Matrix.fromBlocks (0 : Matrix I J ℂ) B C E).rank := by
    rw [hrz,hx]
    omega
  have hlim := hsum.trans_le hcap
  let ix : Fin (H+1) := ⟨B.transpose.rank,by omega⟩
  let iy : Fin (H+1) := ⟨C.rank,by omega⟩
  let iz : Fin (H+1) := ⟨z,by omega⟩
  exact ⟨⟨ix,iy,iz,wz⟩,vz,hsum,B.transpose.rank_le_card_width,
    B.transpose.rank_le_card_height,C.rank_le_card_width,C.rank_le_card_height,
    hzv,hzu,hvz⟩

/-! Keep the residual matrix itself abstract, not only its pivot size.
No Schur expression occurs in the block decomposition or the dependent
chart witness below. -/

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem core_data_of_zero_corner {I J : Type}
    [Fintype I] [Fintype J] [Fintype U]
    (p : ℕ) (D : Matrix (I ⊕ U) (J ⊕ U) ℂ)
    (hzero : ∀ i j, D (.inl i) (.inl j)=0)
    (hcap : p+D.rank ≤ H) :
    ∃ (q : CorePattern U H)
      (vz : ZeroCornerCharts.Param I J q.2.2.2 → ℂ),
      p+q.1.val+q.2.1.val+q.2.2.1.val=p+D.rank ∧
      q.1.val ≤ Fintype.card I ∧ q.1.val ≤ Fintype.card U ∧
      q.2.1.val ≤ Fintype.card J ∧ q.2.1.val ≤ Fintype.card U ∧
      q.2.2.1.val ≤ Fintype.card U-q.1.val ∧
      q.2.2.1.val ≤ Fintype.card U-q.2.1.val ∧
      ∀ i j,eval vz (ZeroCornerCharts.chart q.2.2.2 i j)=D i j := by
  classical
  let B : Matrix I U ℂ := D.submatrix Sum.inl Sum.inr
  let C : Matrix U J ℂ := D.submatrix Sum.inr Sum.inl
  let E : Matrix U U ℂ := D.submatrix Sum.inr Sum.inr
  have hD : D=Matrix.fromBlocks (0 : Matrix I J ℂ) B C E := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => exact hzero i j
      | inr j => rfl
    | inr i =>
      cases j <;> rfl
  have hRank := congrArg (fun A : Matrix (I ⊕ U) (J ⊕ U) ℂ => p+A.rank) hD.symm
  obtain ⟨q,vz,hsum,hBx,hBy,hCx,hCy,hzx,hzy,hvz⟩ :=
    core_data (H:=H) p B C E (hRank.trans_le hcap)
  refine ⟨q,vz,hsum.trans hRank,hBx,hBy,hCx,hCy,hzx,hzy,?_⟩
  intro i j
  exact (hvz i j).trans (congrFun (congrFun hD i) j).symm

/-! Separate Schur data at an abstract pivot size from the dependent
marked chart. Keep the final reconstruction at an abstract pattern. -/

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem schur_core_data {I : Type} [Fintype I] [Fintype U]
    (M : Matrix (I ⊕ U) (I ⊕ U) ℂ) (hr : M.rank ≤ H)
    (p : ℕ) (r e : Fin p ↪ I)
    (hc : (MarkedSchurReconstruction.marked M).rank=p)
    (hd : ((MarkedSchurReconstruction.marked M).submatrix r e).det ≠ 0) :
    ∃ (q : CorePattern U H)
      (vz : ZeroCornerCharts.Param (KernelPivotChart.Outside r)
        (KernelPivotChart.Outside e) q.2.2.2 → ℂ),
      p+q.1.val+q.2.1.val+q.2.2.1.val=M.rank ∧
      q.1.val ≤ Fintype.card I-p ∧ q.1.val ≤ Fintype.card U ∧
      q.2.1.val ≤ Fintype.card I-p ∧ q.2.1.val ≤ Fintype.card U ∧
      q.2.2.1.val ≤ Fintype.card U-q.1.val ∧
      q.2.2.1.val ≤ Fintype.card U-q.2.1.val ∧
      ∀ i j,eval vz (ZeroCornerCharts.chart q.2.2.2 i j)=
        MarkedSchurReconstruction.residual M r e i j := by
  classical
  let D : Matrix (KernelPivotChart.Outside r ⊕ U)
      (KernelPivotChart.Outside e ⊕ U) ℂ :=
    MarkedSchurReconstruction.residual M r e
  have hD₀ : ∀ i j,D (.inl i) (.inl j)=0 :=
    MarkedSchurReconstruction.residual_corner M r e hd hc
  have htotal : M.rank=p+D.rank :=
    MarkedSchurReconstruction.rank_eq M r e hd
  have hcap : p+D.rank ≤ H := htotal.symm.le.trans hr
  obtain ⟨q,vz,hsum,hBx,hBy,hCx,hCy,hzx,hzy,hvz⟩ :=
    core_data_of_zero_corner (H:=H) p D hD₀ hcap
  have hBx' : q.1.val ≤ Fintype.card I-p := by
    calc
      q.1.val ≤ Fintype.card (KernelPivotChart.Outside r) := hBx
      _ = Fintype.card I-p := MultiRadialFiniteCover.outside_card r
  have hCx' : q.2.1.val ≤ Fintype.card I-p := by
    calc
      q.2.1.val ≤ Fintype.card (KernelPivotChart.Outside e) := hCx
      _ = Fintype.card I-p := MultiRadialFiniteCover.outside_card e
  exact ⟨q,vz,hsum.trans htotal.symm,hBx',hBy,hCx',hCy,hzx,hzy,hvz⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem assemble_cover [∀ s,Fintype (T s)] [Fintype U]
    (w : Pattern T U H) (M : Matrix (Axis T U) (Axis T U) ℂ)
    (vm : MP w → ℂ) (vz : ZP w → ℂ)
    (hm : ∀ i j,eval vm (MarkedBlockCharts.chart w.2.1 i j)=
      MarkedSchurReconstruction.marked M i j)
    (hz : ∀ i j,eval vz (ZeroCornerCharts.chart (localPattern w) i j)=
      MarkedSchurReconstruction.residual M (mr w) (mc w) i j)
    (hd : ((MarkedSchurReconstruction.marked M).submatrix (mr w) (mc w)).det ≠ 0)
    (hc : (MarkedSchurReconstruction.marked M).rank=c w)
    (hsum : c w+xrank w+yrank w+zrank w=M.rank)
    (hBx : xrank w ≤ Fintype.card (Marked T)-c w)
    (hBy : xrank w ≤ Fintype.card U)
    (hCx : yrank w ≤ Fintype.card (Marked T)-c w)
    (hCy : yrank w ≤ Fintype.card U)
    (hzx : zrank w ≤ Fintype.card U-xrank w)
    (hzy : zrank w ≤ Fintype.card U-yrank w) :
    ∃ (w : Pattern T U H) (v : Param w → ℂ) (a : ℂ),
      a ≠ 0 ∧
      c w+xrank w+yrank w+zrank w=M.rank ∧
      (MarkedSchurReconstruction.marked M).rank=c w ∧
      c w ≤ Fintype.card (Marked T) ∧
      xrank w ≤ Fintype.card (Marked T)-c w ∧ xrank w ≤ Fintype.card U ∧
      yrank w ≤ Fintype.card (Marked T)-c w ∧ yrank w ≤ Fintype.card U ∧
      zrank w ≤ Fintype.card U-xrank w ∧ zrank w ≤ Fintype.card U-yrank w ∧
      (chart w).map (eval v)=a • M := by
  classical
  obtain ⟨v,hrep⟩ := recover_of_charts w M vm vz hm hz hd
  have hrC : c w ≤ Fintype.card (Marked T) := by
    rw [← hc]
    exact (MarkedSchurReconstruction.marked M).rank_le_card_width
  exact ⟨w,v,((MarkedSchurReconstruction.marked M).submatrix (mr w) (mc w)).det,
    hd,hsum,hc,hrC,hBx,hBy,hCx,hCy,hzx,hzy,hrep⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem residual_cover [∀ s,Fintype (T s)] [Fintype U]
    (M : Matrix (Axis T U) (Axis T U) ℂ) (hr : M.rank ≤ H)
    (d : S → Fin (H+1))
    (em : MarkedBlockCharts.Pattern (T:=T) (fun s => (d s).val))
    (vm : MarkedBlockCharts.Param em → ℂ)
    (r e : Fin (pivotSize d) ↪ Marked T)
    (hc : (MarkedSchurReconstruction.marked M).rank=pivotSize d)
    (hd : ((MarkedSchurReconstruction.marked M).submatrix r e).det ≠ 0)
    (hm : ∀ i j,eval vm (MarkedBlockCharts.chart em i j)=
      MarkedSchurReconstruction.marked M i j) :
    ∃ (w : Pattern T U H) (v : Param w → ℂ) (a : ℂ),
      a ≠ 0 ∧
      c w+xrank w+yrank w+zrank w=M.rank ∧
      (MarkedSchurReconstruction.marked M).rank=c w ∧
      c w ≤ Fintype.card (Marked T) ∧
      xrank w ≤ Fintype.card (Marked T)-c w ∧ xrank w ≤ Fintype.card U ∧
      yrank w ≤ Fintype.card (Marked T)-c w ∧ yrank w ≤ Fintype.card U ∧
      zrank w ≤ Fintype.card U-xrank w ∧ zrank w ≤ Fintype.card U-yrank w ∧
      (chart w).map (eval v)=a • M := by
  classical
  obtain ⟨q,vz,hsum,hBx,hBy,hCx,hCy,hzx,hzy,hResidual⟩ :=
    schur_core_data (H:=H) M hr (pivotSize d) r e hc hd
  let w : Pattern T U H := ⟨d,em,r,e,q⟩
  exact assemble_cover w M vm vz hm hResidual hd hc hsum hBx hBy hCx hCy hzx hzy

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
/-- Cover an actual matrix by its actual marked block ranks,
rank-size pivot and residual strips. No freely chosen
nonexistent Schur coefficients are used. -/
theorem covers [∀ s,Fintype (T s)] [Fintype U]
    (M : Matrix (Axis T U) (Axis T U) ℂ) (hM : carrier M) (hr : M.rank ≤ H) :
    ∃ (w : Pattern T U H) (v : Param w → ℂ) (a : ℂ),
      a ≠ 0 ∧
      c w+xrank w+yrank w+zrank w=M.rank ∧
      (MarkedSchurReconstruction.marked M).rank=c w ∧
      c w ≤ Fintype.card (Marked T) ∧
      xrank w ≤ Fintype.card (Marked T)-c w ∧ xrank w ≤ Fintype.card U ∧
      yrank w ≤ Fintype.card (Marked T)-c w ∧ yrank w ≤ Fintype.card U ∧
      zrank w ≤ Fintype.card U-xrank w ∧ zrank w ≤ Fintype.card U-yrank w ∧
      (chart w).map (eval v)=a • M := by
  classical
  obtain ⟨d,em,vm,r,e,hc,hd,hm⟩ := marked_data M hM hr
  exact residual_cover M hr d em vm r e hc hd hm

set_option maxHeartbeats 4000000 in
/-- Explicit finite affine-stratum budget, exactly the original
structured proof's maximum, written as a universal inequality.
The normalized cover allows E equal to this bound. -/
theorem radial_open [∀ s,Fintype (T s)] [Fintype U]
    {R : Type} [Fintype R] (G : ℕ) (hG : ∀ s,Fintype.card (T s) ≤ G)
    (hAxis : Nonempty (Axis T U))
    (hb : ∀ c x y z : ℕ,c+x+y+z ≤ H →
      c ≤ Fintype.card (Marked T) → (G=1 → c=0) →
      x ≤ Fintype.card (Marked T)-c → x ≤ Fintype.card U →
      y ≤ Fintype.card (Marked T)-c → y ≤ Fintype.card U →
      z ≤ Fintype.card U-x → z ≤ Fintype.card U-y →
      cost (Fintype.card (Marked T)) (Fintype.card U) G c x y z ≤ Fintype.card R) :
    ∃ P : MvPolynomial (R × (Axis T U ⊕ Axis T U)) ℂ,P ≠ 0 ∧
      ∀ v : R × (Axis T U ⊕ Axis T U) → ℂ,eval v P ≠ 0 →
        ∀ M : Matrix (Axis T U) (Axis T U) ℂ,carrier M → M.rank ≤ H →
          (∀ r,(∑ i,∑ j,M i j*v (r,.inl i)*v (r,.inr j))=0) → M=0 := by
  classical
  let K := {w : Pattern T U H // Nat.card (Param w) ≤ Fintype.card R}
  let : Fintype K := Fintype.ofFinite _
  let C₀ : Set (Matrix (Axis T U) (Axis T U) ℂ) :=
    {M | carrier M ∧ M.rank ≤ H}
  have hdim (w : K) : Fintype.card (Param w.val) ≤ Fintype.card R := by
    rw [← Nat.card_eq_fintype_card]
    exact w.property
  have hcover (M : Matrix (Axis T U) (Axis T U) ℂ) (hM : M ∈ C₀) (hn : M ≠ 0) :
      ∃ (w : K) (u : Param w.val → ℂ) (q : Param w.val) (a : ℂ),
        u q=1 ∧ a ≠ 0 ∧ ∀ i j,eval u (chart w.val i j)=a*M i j := by
    obtain ⟨w,v,a,ha,hr,hrmarked,hc,hx,hxu,hy,hyu,hzx,hzy,he⟩ := covers M hM.1 hM.2
    have hc0 : G=1 → c w=0 := by
      intro hg
      have hz := marked_zero_of_singleton M hM.1 (fun s => hg ▸ hG s)
      rw [hz,Matrix.rank_zero] at hrmarked
      exact hrmarked.symm
    have hcard : Nat.card (Param w) ≤ Fintype.card R :=
      (card_le w G hG).trans (hb _ _ _ _ (hr.trans_le hM.2) hc hc0 hx hxu hy hyu hzx hzy)
    have hentry : ∃ i j,eval v (chart w i j) ≠ 0 := by
      by_contra! h
      apply hn
      ext i j
      have H := congrFun (congrFun he i) j
      change eval v (chart w i j)=a*M i j at H
      rw [h i j] at H
      exact (mul_eq_zero.mp H.symm).resolve_left ha
    have hs (b : ℂ) (x : Param w → ℂ) (i j : Axis T U) :
        eval (NormalizedChartExclusion.rescale (weight w) b x) (chart w i j)=
          b^(c w+1)*eval x (chart w i j) :=
      congrFun (congrFun (scale w x b) i) j
    obtain ⟨q,u,b,hq,hb,hrep⟩ := NormalizedChartExclusion.normalize_weighted
      (chart w) (weight w) (c w+1) (by omega) hs v hentry
    refine ⟨⟨w,hcard⟩,u,q,b*a,hq,mul_ne_zero hb ha,?_⟩
    intro i j
    rw [hrep i j]
    have H := congrFun (congrFun he i) j
    change eval v (chart w i j)=a*M i j at H
    rw [H,mul_assoc]
  obtain ⟨P,hP,hgood⟩ := NormalizedChartExclusion.exclusion (R:=R)
    (fun w : K => Param w.val) (fun w => chart w.val) C₀ hAxis hdim hcover
  exact ⟨P,hP,fun v hv M hM hr hrad => hgood v hv M ⟨hM,hr⟩ hrad⟩


end ResearchVerification.Friedland.SquareH2.StructuredMinrankCover

end

-- ResearchVerification.Friedland.SquareH2.StructuredClosedBudget
section


/-! Connect the exact natural chart counts to the previously
proved integer Schur-cost inequality. All truncated subtractions
are justified by the actual feasible ranks. This is the closed
structured minrank gate used by the large odd-axis schedules. -/

namespace ResearchVerification.Friedland.SquareH2.StructuredClosedBudget

open Matrix MvPolynomial
open scoped BigOperators Classical

theorem cast_cost (k u G c x y z : ℕ)
    (hG : 1 ≤ G) (hc : c ≤ k)
    (hx : x ≤ k-c) (hxu : x ≤ u)
    (hy : y ≤ k-c) (hyu : y ≤ u)
    (hzx : z ≤ u-x) (hzy : z ≤ u-y) :
    (StructuredMinrankCover.cost k u G c x y z : ℤ)=
      PairIncidenceArithmetic.schurCost k u G c x y z := by
  have h1 : 1 ≤ 2*G := by omega
  have h2 : x ≤ k-c+u := le_trans hx (by omega)
  have h3 : y ≤ k-c+u := by omega
  have h4 : z ≤ (u-y)+(u-x) := le_trans hzy (by omega)
  unfold StructuredMinrankCover.cost PairIncidenceArithmetic.schurCost
    PairIncidenceArithmetic.residualCost
  push_cast [Nat.cast_sub h1,Nat.cast_sub hc,Nat.cast_sub h2,Nat.cast_sub h3,
    Nat.cast_sub hxu,Nat.cast_sub hyu,Nat.cast_sub h4]
  ring

theorem cost_closed (k u G H c x y z : ℕ)
    (hG : 1 ≤ G) (hHk : H ≤ k) (hHu : H ≤ 2*u)
    (hgap : 2*G-1 ≤ k-H)
    (hr : c+x+y+z ≤ H) (hc : c ≤ k)
    (hx : x ≤ k-c) (hxu : x ≤ u)
    (hy : y ≤ k-c) (hyu : y ≤ u)
    (hzx : z ≤ u-x) (hzy : z ≤ u-y) :
    (StructuredMinrankCover.cost k u G c x y z : ℤ) ≤
      (H:ℤ)*(k+2*u)-(3*(H:ℤ)^2+3)/4 := by
  rw [cast_cost k u G c x y z hG hc hx hxu hy hyu hzx hzy]
  have hg : (2:ℤ)*G-1 ≤ (k:ℤ)-H := by
    have H₀ : ((2*G-1 : ℕ):ℤ) ≤ ((k-H : ℕ):ℤ) := by exact_mod_cast hgap
    push_cast [Nat.cast_sub (show 1 ≤ 2*G by omega),Nat.cast_sub hHk] at H₀
    exact H₀
  have hr' : (c:ℤ)+x+y+z ≤ H := by exact_mod_cast hr
  have hHk' : (H:ℤ) ≤ k := by exact_mod_cast hHk
  have hHu' : (H:ℤ) ≤ 2*u := by exact_mod_cast hHu
  exact PairIncidenceArithmetic.schur_closed_bound k u G H c x y z
    (by positivity) (by positivity) (by positivity) (by positivity)
    hHk' hHu' hg hr'

/-- The geometric structured exclusion with the exact closed
bound and equality at the external budget. -/
theorem radial_open {S U R : Type} {T : S → Type}
    [Fintype S] [∀ s,Fintype (T s)] [Fintype U] [Fintype R]
    (G H : ℕ) (hGpos : 1 ≤ G) (hG : ∀ s,Fintype.card (T s) ≤ G)
    (hAxis : Nonempty (StructuredMinrankCover.Axis T U))
    (hHk : H ≤ Fintype.card (StructuredMinrankCover.Marked T))
    (hHu : H ≤ 2*Fintype.card U)
    (hgap : 2*G-1 ≤ Fintype.card (StructuredMinrankCover.Marked T)-H)
    (hbudget : (H:ℤ)*((Fintype.card (StructuredMinrankCover.Marked T):ℤ)+
      2*Fintype.card U)-(3*(H:ℤ)^2+3)/4 ≤ Fintype.card R) :
    ∃ P : MvPolynomial (R × (StructuredMinrankCover.Axis T U ⊕
        StructuredMinrankCover.Axis T U)) ℂ,P ≠ 0 ∧
      ∀ v : R × (StructuredMinrankCover.Axis T U ⊕
          StructuredMinrankCover.Axis T U) → ℂ,eval v P ≠ 0 →
        ∀ M : Matrix (StructuredMinrankCover.Axis T U) (StructuredMinrankCover.Axis T U) ℂ,
          StructuredMinrankCover.carrier M → M.rank ≤ H →
          (∀ r,(∑ i,∑ j,M i j*v (r,.inl i)*v (r,.inr j))=0) → M=0 := by
  apply StructuredMinrankCover.radial_open (H:=H) G hG hAxis
  intro c x y z hr hc _ hx hxu hy hyu hzx hzy
  have HH := cost_closed (Fintype.card (StructuredMinrankCover.Marked T))
    (Fintype.card U) G H c x y z hGpos hHk hHu hgap hr hc hx hxu hy hyu hzx hzy
  exact_mod_cast HH.trans hbudget


end ResearchVerification.Friedland.SquareH2.StructuredClosedBudget

end

-- ResearchVerification.Friedland.SquareH2.PairStructuredMinrank
section



/-! Apply the actual structured scalar gate to every contraction
of the literal normalized two-plane conormal. The partition is
exactly the equal-slope fibers of its given own directions.
Transport the same external pair variables by a coordinate
equivalence, and multiply with the previously verified sparse
first-rank-one exclusion polynomial. This does not presume that
contractions are nonzero or that their entries are independent. -/

namespace ResearchVerification.Friedland.SquareH2.PairStructuredMinrank

open MvPolynomial PairOwnConormal PairLocalMinrank
open scoped BigOperators Classical

variable {I U R : Type}

abbrev Group (t : I → ℂ) := Set.range t
abbrev Fiber (t : I → ℂ) (s : Group t) := {i : I // t i=s.val}

instance groupFinite [Finite I] (t : I → ℂ) : Finite (Group t) :=
  Finite.of_surjective (fun i : I => (⟨t i,⟨i,rfl⟩⟩ : Group t))
    (by rintro ⟨s,⟨i,rfl⟩⟩; exact ⟨i,rfl⟩)

noncomputable instance groupFintype [Fintype I] (t : I → ℂ) :
    Fintype (Group t) := Fintype.ofFinite _

noncomputable def groupEquiv (t : I → ℂ) : (Σ s : Group t,Fiber t s) ≃ I :=
  Equiv.ofBijective (fun a => a.2.val) (by
    constructor
    · rintro ⟨s,i⟩ ⟨v,j⟩ h
      have hs : s=v := Subtype.ext (i.property.symm.trans
        ((congrArg t h).trans j.property))
      subst v
      have hj : i=j := Subtype.ext h
      subst j
      rfl
    · intro i
      exact ⟨⟨⟨t i,⟨i,rfl⟩⟩,⟨i,rfl⟩⟩,rfl⟩)

theorem groupEquiv_apply (t : I → ℂ) (a : Σ s : Group t,Fiber t s) :
    groupEquiv t a=a.2.val := rfl

noncomputable def axisEquiv (t : I → ℂ) :
    StructuredMinrankCover.Axis (Fiber t) U ≃ Axis I U :=
  (groupEquiv t).sumCongr (Equiv.refl U)

noncomputable def varsEquiv (t : I → ℂ) :
    (R × (StructuredMinrankCover.Axis (Fiber t) U ⊕
      StructuredMinrankCover.Axis (Fiber t) U)) ≃ Points I U R :=
  (Equiv.refl R).prodCongr ((axisEquiv t).sumCongr (axisEquiv t))

theorem fiber_bound [Fintype I] (t : I → ℂ) (G : ℕ)
    (hG : ∀ g : Option I,Nat.card (PairSupportCardinality.Group t g) ≤ G)
    (s : Group t) : Fintype.card (Fiber t s) ≤ G := by
  classical
  obtain ⟨j,hj⟩ := s.property
  let f : Fiber t s → PairSupportCardinality.Group t (some j) :=
    fun i => ⟨i.val,⟨j,rfl,i.property.trans hj.symm⟩⟩
  have hf : Function.Injective f := by
    intro a b H
    apply Subtype.ext
    exact congrArg (fun q : PairSupportCardinality.Group t (some j) => q.val) H
  rw [← Nat.card_eq_fintype_card]
  exact (Nat.card_le_card_of_injective f hf).trans (hG (some j))

/-- Pull back the exact scalar exclusion along the real marked
slope partition. This is a common polynomial in the original
radial coordinates, independent of the tested tensor. -/
theorem scalar_open [Fintype I] [Fintype U] [Fintype R]
    (t : I → ℂ) (G H : ℕ)
    (hG : ∀ g : Option I,Nat.card (PairSupportCardinality.Group t g) ≤ G)
    (hAxis : Nonempty (Axis I U))
    (hb : ∀ c x y z : ℕ,c+x+y+z ≤ H → c ≤ Fintype.card I →
      (G=1 → c=0) →
      x ≤ Fintype.card I-c → x ≤ Fintype.card U →
      y ≤ Fintype.card I-c → y ≤ Fintype.card U →
      z ≤ Fintype.card U-x → z ≤ Fintype.card U-y →
      StructuredMinrankCover.cost (Fintype.card I) (Fintype.card U)
        G c x y z ≤ Fintype.card R) :
    ∃ P : MvPolynomial (Points I U R) ℂ,P ≠ 0 ∧
      ∀ v : Points I U R → ℂ,eval v P ≠ 0 →
        ∀ (F : Tensor I U) (a : Fin 2 → ℂ),Conditions t F → Radial v F →
          (contraction F a).rank ≤ H → contraction F a=0 := by
  classical
  let E := axisEquiv (U:=U) t
  have hE : Nonempty (StructuredMinrankCover.Axis (Fiber t) U) :=
    ⟨E.symm (Classical.choice hAxis)⟩
  have hk : Fintype.card (StructuredMinrankCover.Marked (Fiber t))=Fintype.card I :=
    Fintype.card_congr (groupEquiv t)
  obtain ⟨Q,hQ,hgood⟩ := StructuredMinrankCover.radial_open
    (T:=Fiber t) (U:=U) (H:=H) (R:=R) G (fiber_bound t G hG) hE (by
      simpa only [hk] using hb)
  let V := varsEquiv (U:=U) (R:=R) t
  have hP : rename V Q ≠ 0 := by
    intro hz
    apply hQ
    apply (rename_injective V V.injective)
    simpa only [map_zero] using hz
  refine ⟨rename V Q,hP,?_⟩
  intro v hv F a hF hrad hr
  rw [eval_rename] at hv
  let M := contraction F a
  let N := M.submatrix E E
  have hN : StructuredMinrankCover.carrier N := by
    constructor
    · rintro ⟨s,i⟩ ⟨s',j⟩ h
      change (∑ l,a l*F (l,.inl i.val,.inl j.val))=0
      apply MarkedBlockCharts.different_slope_zero t F hF a i.val j.val
      intro ht
      exact h (Subtype.ext (i.property.symm.trans (ht.trans j.property)))
    · rintro ⟨s,i⟩
      change (∑ l,a l*F (l,.inl i.val,.inl i.val))=0
      exact MarkedBlockCharts.marked_diagonal_zero t F hF a i.val
  have hNr : N.rank ≤ H := by
    rw [Matrix.rank_submatrix]
    exact hr
  have hradN (r : R) :
      (∑ i,∑ j,N i j*(v ∘ V) (r,.inl i)*(v ∘ V) (r,.inr j))=0 := by
    change (∑ i,∑ j,M (E i) (E j)*v (r,.inl (E i))*v (r,.inr (E j)))=0
    calc
      _ = ∑ i,∑ j : Axis I U,M (E i) j*v (r,.inl (E i))*v (r,.inr j) := by
        apply Finset.sum_congr rfl
        intro i _
        exact E.sum_comp (fun j => M (E i) j*v (r,.inl (E i))*v (r,.inr j))
      _ = ∑ i : Axis I U,∑ j : Axis I U,M i j*v (r,.inl i)*v (r,.inr j) :=
        E.sum_comp (fun i => ∑ j : Axis I U,M i j*v (r,.inl i)*v (r,.inr j))
      _ = 0 := contraction_radial F v hrad a r
  have hz := hgood (v ∘ V) hv N hN hNr hradN
  ext i j
  have HH := congrFun (congrFun hz (E.symm i)) (E.symm j)
  change M (E (E.symm i)) (E (E.symm j))=0 at HH
  change M i j = (0 : ℂ)
  simpa only [Equiv.apply_symm_apply] using HH

/-- The structured and sparse gates together imply the full
nonzero-direction intrinsic minrank, including the zero
contraction case. This is the exact gate needed by the outgoing
group detector, not merely an ambient rank estimate. -/
theorem minrank_open [Fintype I] [Fintype U] [Fintype R]
    (t : I → ℂ) (G H : ℕ)
    (hG : ∀ g : Option I,Nat.card (PairSupportCardinality.Group t g) ≤ G)
    (hAxis : Nonempty (Axis I U))
    (hs : (Fintype.card U+G)^2-G ≤ Fintype.card R)
    (hb : ∀ c x y z : ℕ,c+x+y+z ≤ H → c ≤ Fintype.card I →
      (G=1 → c=0) →
      x ≤ Fintype.card I-c → x ≤ Fintype.card U →
      y ≤ Fintype.card I-c → y ≤ Fintype.card U →
      z ≤ Fintype.card U-x → z ≤ Fintype.card U-y →
      StructuredMinrankCover.cost (Fintype.card I) (Fintype.card U)
        G c x y z ≤ Fintype.card R) :
    ∃ P : MvPolynomial (Points I U R) ℂ,P ≠ 0 ∧
      ∀ v : Points I U R → ℂ,eval v P ≠ 0 →
        ∀ F : Tensor I U,Conditions t F → Radial v F → F ≠ 0 →
          ∀ a : Fin 2 → ℂ,a ≠ 0 → H < (contraction F a).rank := by
  have hsparse (g : Option I) :
      Nat.card (PairRankOneExclusion.Support (U:=U) t g) ≤ Fintype.card R := by
    rw [PairSupportCardinality.support_card]
    exact ((PairSupportCardinality.support_size_monotone
      (Fintype.card U)) (hG g)).trans hs
  obtain ⟨A,hA,ha⟩ := scalar_open (R:=R) t G H hG hAxis hb
  obtain ⟨B,hB,hb⟩ := rank_one_open (R:=R) t hsparse
  refine ⟨A*B,mul_ne_zero hA hB,?_⟩
  intro v hv F hF hr hn a hdir
  rw [map_mul] at hv
  by_contra! h
  have hz := ha v (left_ne_zero_of_mul hv) F a hF hr h
  exact hn (hb v (right_ne_zero_of_mul hv) F hF hr a hdir hz)


end ResearchVerification.Friedland.SquareH2.PairStructuredMinrank

end

-- ResearchVerification.Friedland.SquareH2.PairLocalCorank
section



/-! Exact rank lower bound for radial evaluations on an arbitrary
fixed independent family in the normalized pair conormal. The
ambient rank-one and exact support gates must both hold. Select
min(N,2E) basis vectors before choosing the external tuple.
Projectivization removes one parameter, so equality at N=2E is
included. No additional radial pairs are spent. -/

namespace ResearchVerification.Friedland.SquareH2.PairLocalCorank

open PairOwnConormal PairLocalMinrank ProjectiveLinearRadial MvPolynomial
open scoped BigOperators

variable {I U R K : Type} [Fintype I] [Fintype U] [Fintype R] [Fintype K]

abbrev Coefficients (K I U : Type) :=
  Coeff K (Axis I U) (Axis I U) 2

def basisTensor (B : Coefficients K I U) (k : K) : Tensor I U :=
  fun q => B k q.1 q.2.1 q.2.2

noncomputable def tensor (B : Coefficients K I U) (f : K → ℂ) :
    Tensor I U := ∑ k,f k • basisTensor B k

omit [Fintype I] [Fintype U] in
theorem tensor_apply (B : Coefficients K I U) (f : K → ℂ)
    (l : Fin 2) (i j : Axis I U) :
    tensor B f (l,i,j)=value B f l i j := by
  simp [tensor,basisTensor,value]

omit [Fintype I] [Fintype U] in
theorem tensor_conditions (t : I → ℂ) (B : Coefficients K I U)
    (h : ∀ k,Conditions t (basisTensor B k)) (f : K → ℂ) :
    Conditions t (tensor B f) := by
  change tensor B f ∈ space t
  unfold tensor
  exact (space t).sum_mem (fun k _ => (space t).smul_mem (f k) (h k))

omit [Fintype I] [Fintype U] in
theorem tensor_nonzero (B : Coefficients K I U)
    (h : LinearIndependent ℂ (basisTensor B)) (f : K → ℂ) (hf : f ≠ 0) :
    tensor B f ≠ 0 := by
  intro hz
  apply hf
  funext k
  exact Fintype.linearIndependent_iff.mp h f hz k

noncomputable def evaluation (B : Coefficients K I U)
    (v : Points I U R → ℂ) : Matrix (R × Fin 2) K ℂ :=
  fun q k => ∑ i,∑ j,B k q.2 i j*v (q.1,.inl i)*v (q.1,.inr j)

omit [Fintype R] in
theorem evaluation_apply (B : Coefficients K I U)
    (v : Points I U R → ℂ) (f : K → ℂ) (r : R) (l : Fin 2) :
    (evaluation B v).mulVec f (r,l)=
      ∑ i,∑ j,tensor B f (l,i,j)*v (r,.inl i)*v (r,.inr j) := by
  change (∑ k,(∑ i,∑ j,B k l i j*v (r,.inl i)*v (r,.inr j))*f k)=_
  simp only [tensor_apply,value,Finset.sum_mul]
  calc
    _ = ∑ i : Axis I U,∑ k : K,∑ j : Axis I U,
        B k l i j*v (r,.inl i)*v (r,.inr j)*f k := by
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring

omit [Fintype R] in
theorem radial_of_zero (B : Coefficients K I U)
    (v : Points I U R → ℂ) (f : K → ℂ)
    (h : (evaluation B v).mulVec f=0) :
    Radial v (tensor B f) := by
  intro r l
  rw [← evaluation_apply]
  exact congrFun h (r,l)

omit [Fintype R] in
theorem actual_radial (B : Coefficients K I U)
    (v : Points I U R → ℂ) (f : K → ℂ) (h : Radial v (tensor B f)) (r : R) :
    (MultiRadialSelection.rows (value B f)
      (fun i => v (r,.inl i))).mulVec (fun j => v (r,.inr j))=0 := by
  funext l
  change (∑ j : Axis I U,(∑ i : Axis I U,value B f l i j*
    v (r,.inl i))*v (r,.inr j))=0
  simp_rw [← tensor_apply]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact h r l

/-- On a common nonzero polynomial open, every selected independent
family of at most 2E actual own-conormal tensors is detected. -/
theorem injection_open (t : I → ℂ) (B : Coefficients K I U)
    (hc : ∀ k,Conditions t (basisTensor B k))
    (hi : LinearIndependent ℂ (basisTensor B))
    (hm : 2 ≤ Fintype.card (Axis I U))
    (hamb : Fintype.card (Axis I U)+Fintype.card (Axis I U)-1 ≤ Fintype.card R)
    (hs : ∀ g : Option I,Nat.card (PairRankOneExclusion.Support (U:=U) t g) ≤ Fintype.card R)
    (hN : Fintype.card K ≤ Fintype.card R*2) :
    ∃ Q : MvPolynomial (Points I U R) ℂ,Q ≠ 0 ∧
      ∀ v : Points I U R → ℂ,eval v Q ≠ 0 →
        Function.Injective (evaluation B v).mulVec := by
  obtain ⟨A,hA,hmin⟩ := PairLocalMinrank.minrank_open (R:=R) t hm hamb hs
  obtain ⟨P,hP,hdet⟩ := projective_open (R:=R) B hm hm hN
  refine ⟨A*P,mul_ne_zero hA hP,?_⟩
  intro v hv
  rw [map_mul] at hv
  have hzero (f : K → ℂ) (hf : (evaluation B v).mulVec f=0) : f=0 := by
    by_contra hn
    have hr := radial_of_zero B v f hf
    have hF := tensor_conditions t B hc f
    have hne := tensor_nonzero B hi f hn
    have hM := hmin v (left_ne_zero_of_mul hv) (tensor B f) hF hr hne
    have he : (fun l i j => tensor B f (l,i,j))=value B f := by
      funext l i j
      exact tensor_apply B f l i j
    rw [he] at hM
    exact hn (hdet v (right_ne_zero_of_mul hv) f hM (actual_radial B v f hr))
  change Function.Injective (evaluation B v).mulVecLin
  apply LinearMap.ker_eq_bot.mp
  exact LinearMap.ker_eq_bot'.mpr hzero

/-- The sharp rank permitted by dimensions in this sufficient
minrank regime. Select actual independent basis vectors, rather
than pretending the radial equations are all independent. -/
theorem rank_open (t : I → ℂ) (B : Coefficients K I U)
    (hc : ∀ k,Conditions t (basisTensor B k))
    (hi : LinearIndependent ℂ (basisTensor B))
    (hm : 2 ≤ Fintype.card (Axis I U))
    (hamb : Fintype.card (Axis I U)+Fintype.card (Axis I U)-1 ≤ Fintype.card R)
    (hs : ∀ g : Option I,Nat.card (PairRankOneExclusion.Support (U:=U) t g) ≤ Fintype.card R) :
    ∃ Q : MvPolynomial (Points I U R) ℂ,Q ≠ 0 ∧
      ∀ v : Points I U R → ℂ,eval v Q ≠ 0 →
        (evaluation B v).rank=min (Fintype.card K) (2*Fintype.card R) := by
  classical
  let h := min (Fintype.card K) (2*Fintype.card R)
  let e : Fin h ↪ K := ⟨fun i => (Fintype.equivFin K).symm
    (Fin.castLE (Nat.min_le_left _ _) i),
    fun i j H => Fin.ext (congrArg (fun a : Fin (Fintype.card K) => a.val)
      ((Fintype.equivFin K).symm.injective H))⟩
  let D : Coefficients (Fin h) I U := fun k => B (e k)
  have hc' (k : Fin h) : Conditions t (basisTensor D k) := hc (e k)
  have hi' : LinearIndependent ℂ (basisTensor D) := hi.comp e e.injective
  obtain ⟨Q,hQ,hgood⟩ := injection_open (R:=R) t D hc' hi' hm hamb hs (by
    rw [Fintype.card_fin]
    exact (Nat.min_le_right _ _).trans_eq (Nat.mul_comm _ _))
  refine ⟨Q,hQ,?_⟩
  intro v hv
  have he : evaluation D v=(evaluation B v).submatrix id e := by
    ext r k
    rfl
  have hr : (evaluation D v).rank=h := by
    change Module.finrank ℂ (LinearMap.range (evaluation D v).mulVecLin)=h
    rw [LinearMap.finrank_range_of_inj (hgood v hv),
      Module.finrank_pi,Fintype.card_fin]
  apply le_antisymm
  · apply le_min (Matrix.rank_le_card_width _)
    simpa only [Fintype.card_prod,Fintype.card_fin,mul_comm] using
      Matrix.rank_le_card_height (evaluation B v)
  · change h≤(evaluation B v).rank
    rw [he] at hr
    rw [← hr]
    exact Matrix.rank_submatrix_le _ _ _


end ResearchVerification.Friedland.SquareH2.PairLocalCorank

end

-- ResearchVerification.Friedland.SquareH2.PairExactCorank
section


/-! Exact normalized local pair corank in the sufficient external
ambient-minrank regime. Choose a basis of the ACTUAL own conormal
space, prove the radial evaluation matrix represents the literal
equations, and apply rank-nullity. This does not include the
paper's weaker budget cases, its structured higher-minrank
bound, or the outgoing grouped detector. -/

namespace ResearchVerification.Friedland.SquareH2.PairExactCorank

open PairOwnConormal PairLocalMinrank PairLocalCorank MvPolynomial
open scoped BigOperators

variable {I U R : Type} [Fintype I] [Fintype U] [Fintype R]

noncomputable def chosenBasis (t : I → ℂ) :=
  Module.finBasis ℂ (space (U:=U) t)

noncomputable def coeffs (t : I → ℂ) :
    Coefficients (Fin (Module.finrank ℂ (space (U:=U) t))) I U :=
  fun k l i j => (chosenBasis (U:=U) t k).val (l,i,j)

theorem basis_conditions (t : I → ℂ)
    (k : Fin (Module.finrank ℂ (space (U:=U) t))) :
    Conditions t (basisTensor (coeffs (U:=U) t) k) :=
  (chosenBasis (U:=U) t k).property

theorem basis_independent (t : I → ℂ) :
    LinearIndependent ℂ (basisTensor (coeffs (U:=U) t)) := by
  let b := chosenBasis (U:=U) t
  have h : LinearMap.ker (space (U:=U) t).subtype=⊥ :=
    LinearMap.ker_eq_bot.mpr Subtype.val_injective
  exact b.linearIndependent.map' (space (U:=U) t).subtype h

noncomputable def radialMap (t : I → ℂ) (v : Points I U R → ℂ) :
    space (U:=U) t →ₗ[ℂ] (R × Fin 2 → ℂ) :=
  (evaluation (coeffs (U:=U) t) v).mulVecLin.comp
    (chosenBasis (U:=U) t).equivFun.toLinearMap

omit [Fintype R] in
/-- The chosen coordinates do not change the original radial map. -/
theorem radialMap_apply (t : I → ℂ) (v : Points I U R → ℂ)
    (F : space (U:=U) t) (r : R) (l : Fin 2) :
    radialMap t v F (r,l)=
      ∑ i,∑ j,F.val (l,i,j)*v (r,.inl i)*v (r,.inr j) := by
  let b := chosenBasis (U:=U) t
  let f := b.equivFun F
  have h : tensor (coeffs (U:=U) t) f=F.val := by
    have H := congrArg (fun G : space (U:=U) t => G.val) (b.sum_equivFun F)
    have hb (k : Fin (Module.finrank ℂ (space (U:=U) t))) :
        basisTensor (coeffs (U:=U) t) k = (b k).val := by
      funext q
      obtain ⟨l,i,j⟩ := q
      rfl
    simp only [tensor,hb,f] 
    simpa only [Submodule.coe_sum,Submodule.coe_smul] using H
  change (evaluation (coeffs (U:=U) t) v).mulVec f (r,l)=_
  rw [evaluation_apply,h]

omit [Fintype R] in
theorem ker_iff (t : I → ℂ) (v : Points I U R → ℂ) (F : space (U:=U) t) :
    F∈LinearMap.ker (radialMap t v) ↔ Radial v F.val := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h r l
    rw [← radialMap_apply]
    exact congrFun h (r,l)
  · intro h
    funext q
    obtain ⟨r,l⟩ := q
    exact (radialMap_apply t v F r l).trans (h r l)

omit [Fintype R] in
theorem range_eq (t : I → ℂ) (v : Points I U R → ℂ) :
    LinearMap.range (radialMap t v) =
      LinearMap.range (evaluation (coeffs (U:=U) t) v).mulVecLin := by
  ext f
  change (∃ x,radialMap t v x=f) ↔
    ∃ y,(evaluation (coeffs (U:=U) t) v).mulVecLin y=f
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨(chosenBasis (U:=U) t).equivFun x,hx⟩
  · rintro ⟨y,hy⟩
    refine ⟨(chosenBasis (U:=U) t).equivFun.symm y,?_⟩
    change (evaluation (coeffs (U:=U) t) v).mulVecLin
      ((chosenBasis (U:=U) t).equivFun
        ((chosenBasis (U:=U) t).equivFun.symm y))=f
    rwa [LinearEquiv.apply_symm_apply]

/-- Exact kernel dimension [2u^2+2ku+S-2E]_+ on one common
polynomial open. No first-rank-one or low-rank residual is assumed
away; they are excluded by the stated sufficient gates. -/
theorem corank_open (t : I → ℂ) (G : ℕ)
    (hm : 2 ≤ Fintype.card (Axis I U))
    (hamb : Fintype.card (Axis I U)+Fintype.card (Axis I U)-1 ≤ Fintype.card R)
    (hgroup : ∀ g : Option I,Nat.card (PairSupportCardinality.Group t g) ≤ G)
    (hbudget : (Fintype.card U+G)^2-G ≤ Fintype.card R) :
    ∃ Q : MvPolynomial (Points I U R) ℂ,Q ≠ 0 ∧
      ∀ v : Points I U R → ℂ,eval v Q ≠ 0 →
        Module.finrank ℂ (LinearMap.ker (radialMap t v))=
          2*Fintype.card U*Fintype.card U+2*Fintype.card I*Fintype.card U+
            Nat.card (Same t)-2*Fintype.card R := by
  classical
  have hs (g : Option I) :
      Nat.card (PairRankOneExclusion.Support (U:=U) t g) ≤ Fintype.card R := by
    rw [PairSupportCardinality.support_card]
    exact ((PairSupportCardinality.support_size_monotone
      (Fintype.card U)) (hgroup g)).trans hbudget
  obtain ⟨Q,hQ,hgood⟩ := rank_open (R:=R) t (coeffs (U:=U) t)
    (basis_conditions t) (basis_independent t) hm hamb hs
  refine ⟨Q,hQ,?_⟩
  intro v hv
  have hr := hgood v hv
  rw [Fintype.card_fin] at hr
  have hr' : Module.finrank ℂ (LinearMap.range (radialMap t v))=
      min (Module.finrank ℂ (space (U:=U) t)) (2*Fintype.card R) := by
    rw [range_eq]
    exact hr
  have hk := (radialMap t v).finrank_range_add_finrank_ker
  rw [hr'] at hk
  have hd := PairOwnConormal.finrank_eq (U:=U) t
  rw [← hd]
  omega

/-- For an actual grouped schedule, the additional ambient budget
is automatic when r>=4m, both the withheld outgoing count and
the own count are at most m. This covers the corresponding
large-axis regimes; it is not asserted for all small axes. -/
theorem ambient_budget_of_counts (m r B k : ℕ)
    (hr : 4*m ≤ r) (hB : B ≤ m) (hk : k ≤ m) :
    2*m-1 ≤ r-B-k := by omega


end ResearchVerification.Friedland.SquareH2.PairExactCorank

end

-- ResearchVerification.Friedland.SquareH2.NormalizedAmbientMinrank
section


/-! Use the radial equations of the m actual own coordinate marks
in the ambient scalar minrank gate. First choose the full long-pair
tuple on the common open where its two own m-by-m factor matrices
are invertible. Freeze these matrices and pull the ambient polynomial
back to the external coordinates by the actual invertible maps.
The pullback is nonzero at the inverse-transformed original tuple.

This proves a normalized OPEN condition, not an incompatible second
existential choice of the external factors. The count is m+E, not E. -/

namespace ResearchVerification.Friedland.SquareH2.NormalizedAmbientMinrank

open MvPolynomial Matrix
open scoped BigOperators

variable {m E : ℕ}

abbrev Full (m E : ℕ) := (Fin m ⊕ Fin E) × (Fin m ⊕ Fin m)
abbrev External (m E : ℕ) := Fin E × (Fin m ⊕ Fin m)
abbrev Mat (m : ℕ) := Matrix (Fin m) (Fin m) ℂ

def side (left : Bool) (i : Fin m) : Fin m ⊕ Fin m :=
  if left then .inl i else .inr i

noncomputable def ownPoly (left : Bool) : Matrix (Fin m) (Fin m)
    (MvPolynomial (Full m E) ℂ) :=
  fun i k => X (.inl k,side left i)

def unitTuple : Full m E → ℂ
  | (.inl k,.inl i) => if i=k then 1 else 0
  | (.inl k,.inr i) => if i=k then 1 else 0
  | (.inr _,_) => 0

theorem own_det_eval (left : Bool) (v : Full m E → ℂ) :
    eval v (ownPoly (m:=m) (E:=E) left).det =
      ((ownPoly left).map (eval v)).det := by
  rw [RingHom.map_det,RingHom.mapMatrix_apply]

theorem own_det_nonzero (left : Bool) :
    (ownPoly (m:=m) (E:=E) left).det ≠ 0 := by
  classical
  have h : (ownPoly (m:=m) (E:=E) left).map (eval unitTuple)=
      (1 : Mat m) := by
    ext i k
    cases left <;> simp [ownPoly,side,unitTuple,Matrix.map_apply,Matrix.one_apply]
  intro hz
  have hv := own_det_eval left (unitTuple (m:=m) (E:=E))
  rw [hz,map_zero,h,Matrix.det_one] at hv
  exact zero_ne_one hv

noncomputable def embedPoly (Y Z : Mat m) :
    Full m E → MvPolynomial (External m E) ℂ
  | (.inl k,.inl i) => C (Y i k)
  | (.inl k,.inr j) => C (Z j k)
  | (.inr r,.inl i) => ∑ k,C (Y i k)*X (r,.inl k)
  | (.inr r,.inr j) => ∑ k,C (Z j k)*X (r,.inr k)

def join (Y Z : Mat m) (v : External m E → ℂ) : Full m E → ℂ
  | (.inl k,.inl i) => Y i k
  | (.inl k,.inr j) => Z j k
  | (.inr r,.inl i) => Y.mulVec (fun k => v (r,.inl k)) i
  | (.inr r,.inr j) => Z.mulVec (fun k => v (r,.inr k)) j

theorem eval_embed (Y Z : Mat m) (v : External m E → ℂ) :
    (fun q => eval v (embedPoly Y Z q))=join Y Z v := by
  funext q
  rcases q with ⟨k|r,i|j⟩ <;>
    simp [embedPoly,join,Matrix.mulVec,dotProduct]

noncomputable def pull (Y Z : Mat m) (Q : MvPolynomial (Full m E) ℂ) :
    MvPolynomial (External m E) ℂ :=
  MvPolynomial.aeval (embedPoly Y Z) Q

theorem pull_eval (Y Z : Mat m) (Q : MvPolynomial (Full m E) ℂ)
    (v : External m E → ℂ) :
    eval v (pull Y Z Q)=eval (join Y Z v) Q := by
  have H : (MvPolynomial.aeval v).comp (MvPolynomial.aeval (embedPoly Y Z)) =
      MvPolynomial.aeval (join Y Z v) := by
    ext q
    simp only [AlgHom.comp_apply,MvPolynomial.aeval_X,MvPolynomial.aeval_eq_eval]
    exact congrFun (eval_embed Y Z v) q
  simpa only [pull,AlgHom.comp_apply,MvPolynomial.aeval_eq_eval] using
    DFunLike.congr_fun H Q

def bilinear (A : Mat m) (y z : Fin m → ℂ) : ℂ :=
  dotProduct y (A.mulVec z)

theorem bilinear_eq_sum (A : Mat m) (y z : Fin m → ℂ) :
    bilinear A y z=∑ i,∑ j,A i j*y i*z j := by
  unfold bilinear
  rw [Matrix.dot_mulVec_eq_sum_sum,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem bilinear_transport (A Y Z M : Mat m) (h : Y.transpose*A*Z=M)
    (y z : Fin m → ℂ) :
    bilinear A (Y.mulVec y) (Z.mulVec z)=bilinear M y z := by
  unfold bilinear
  calc
    _ = dotProduct (A.mulVec (Z.mulVec z)) (Y.mulVec y) := dotProduct_comm _ _
    _ = dotProduct y (Y.transpose.mulVec (A.mulVec (Z.mulVec z))) :=
      (Matrix.dotProduct_transpose_mulVec Y y (A.mulVec (Z.mulVec z))).symm
    _ = _ := by rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,h]

noncomputable def basis (i : Fin m) : Fin m → ℂ := Pi.single i 1

theorem basis_image (Y : Mat m) (k : Fin m) :
    Y.mulVec (basis k)=fun i => Y i k := by
  funext i
  simp [basis,Matrix.mulVec,dotProduct,Pi.single_apply,mul_ite]

theorem bilinear_basis (M : Mat m) (k : Fin m) :
    bilinear M (basis k) (basis k)=M k k := by
  rw [bilinear_eq_sum]
  simp [basis,Pi.single_apply,mul_ite]

/-- Every scalar matrix satisfying the fixed own diagonal equations
and the E external radial equations is zero if its rank is <=H,
on a nonempty polynomial open of the normalized external factors. -/
theorem normalized_open (H : ℕ) (hH : 0 < H) (hm : H ≤ m)
    (hbudget : H*(2*m-H) ≤ m+E) :
    ∃ Q : MvPolynomial (External m E) ℂ,Q ≠ 0 ∧
      ∀ v : External m E → ℂ,eval v Q ≠ 0 →
        ∀ M : Mat m,M.rank ≤ H → (∀ i,M i i=0) →
          (∀ r,(∑ i,∑ j,M i j*v (r,.inl i)*v (r,.inr j))=0) → M=0 := by
  classical
  obtain ⟨P,hP,hgood⟩ := AmbientMinrank.radial_minrank_open
    (J:=Fin m) (C:=Fin m) (R:=Fin m ⊕ Fin E) H hH
    (by simpa only [Fintype.card_fin] using hm)
    (by simpa only [Fintype.card_fin] using hm)
    (by simpa only [Fintype.card_sum,Fintype.card_fin,two_mul] using hbudget)
  let PY := (ownPoly (m:=m) (E:=E) true).det
  let PZ := (ownPoly (m:=m) (E:=E) false).det
  have hprod : P*PY*PZ ≠ 0 :=
    mul_ne_zero (mul_ne_zero hP (own_det_nonzero true)) (own_det_nonzero false)
  have hex : ∃ w : Full m E → ℂ,eval w (P*PY*PZ)≠0 := by
    by_contra! h
    apply hprod
    apply MvPolynomial.funext
    intro w
    rw [h w,map_zero]
  obtain ⟨w,hw⟩ := hex
  rw [map_mul,map_mul] at hw
  have hwP := left_ne_zero_of_mul (left_ne_zero_of_mul hw)
  let Y : Mat m := (ownPoly true).map (eval w)
  let Z : Mat m := (ownPoly false).map (eval w)
  have hY : IsUnit Y.det := isUnit_iff_ne_zero.mpr (by
    change ((ownPoly true).map (eval w)).det ≠ 0
    rw [← own_det_eval]
    exact right_ne_zero_of_mul (left_ne_zero_of_mul hw))
  have hZ : IsUnit Z.det := isUnit_iff_ne_zero.mpr (by
    change ((ownPoly false).map (eval w)).det ≠ 0
    rw [← own_det_eval]
    exact right_ne_zero_of_mul hw)
  let v₀ : External m E → ℂ := fun q => q.2.elim
    (fun i => Y⁻¹.mulVec (fun k => w (.inr q.1,.inl k)) i)
    (fun j => Z⁻¹.mulVec (fun k => w (.inr q.1,.inr k)) j)
  have hjoin : join Y Z v₀=w := by
    funext q
    rcases q with ⟨k|r,i|j⟩
    · simp [join,Y,ownPoly,side,Matrix.map_apply]
    · simp [join,Z,ownPoly,side,Matrix.map_apply]
    · change Y.mulVec (Y⁻¹.mulVec (fun k => w (.inr r,.inl k))) i=_
      rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv Y hY,Matrix.one_mulVec]
    · change Z.mulVec (Z⁻¹.mulVec (fun k => w (.inr r,.inr k))) j=_
      rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv Z hZ,Matrix.one_mulVec]
  have hQ : pull Y Z P ≠ 0 := by
    intro hz
    have he := pull_eval Y Z P v₀
    rw [hz,map_zero,hjoin] at he
    exact hwP he.symm
  refine ⟨pull Y Z P,hQ,?_⟩
  intro v hv M hr hd hrad
  rw [pull_eval] at hv
  let A : Mat m := Y.transpose⁻¹*M*Z⁻¹
  have hA : A.rank ≤ H :=
    (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans hr)
  have hYt : IsUnit Y.transpose.det := by simpa only [Matrix.det_transpose] using hY
  have hAZ : A*Z=Y.transpose⁻¹*M := by
    change (Y.transpose⁻¹*M)*Z⁻¹*Z=_
    rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul Z hZ,Matrix.mul_one]
  have hT : Y.transpose*A*Z=M := by
    rw [Matrix.mul_assoc,hAZ,Matrix.mul_nonsing_inv_cancel_left _ _ hYt]
  have hradA (r : Fin m ⊕ Fin E) :
      (∑ i,∑ j,A i j*join Y Z v (r,.inl i)*join Y Z v (r,.inr j))=0 := by
    rw [← bilinear_eq_sum]
    cases r with
    | inl k =>
      change bilinear A (fun i => Y i k) (fun j => Z j k)=0
      rw [← basis_image Y k,← basis_image Z k,bilinear_transport A Y Z M hT,bilinear_basis]
      exact hd k
    | inr k =>
      change bilinear A (Y.mulVec (fun i => v (k,.inl i)))
        (Z.mulVec (fun j => v (k,.inr j)))=0
      rw [bilinear_transport A Y Z M hT,bilinear_eq_sum]
      exact hrad k
  have hzero := hgood (join Y Z v) hv A hA hradA
  rw [hzero,Matrix.mul_zero,Matrix.zero_mul] at hT
  exact hT.symm


end ResearchVerification.Friedland.SquareH2.NormalizedAmbientMinrank

end

-- ResearchVerification.Friedland.SquareGroupedArithmetic
section



/-! Arithmetic part of the existing square grouped-collision proofs:
even-grouped-closure/PROOF.md (A)--(D) and
odd-axis-complete-rank-strata/PROOF.md §7.
The carry decompositions are explicit lists of actual group sizes.
The analytic inequalities are over the rationals, with the exact
thresholds from the paper. Geometry and the finite exceptional
schedules are separate obligations. -/

namespace ResearchVerification.Friedland.SquareGroupedArithmetic

open scoped Nat BigOperators

def carry (groups : List ℕ) : ℕ := (groups.map (fun g => g*(g-1))).sum

theorem carry_append (xs ys : List ℕ) :
    carry (xs++ys)=carry xs+carry ys := by
  simp [carry]

theorem carry_replicate (k g : ℕ) :
    carry (List.replicate k g)=k*(g*(g-1)) := by
  simp [carry]

def remFour : Fin 6 → List ℕ :=
  ![[],[2],[2,2],[3],[3,2],[3,2,2]]

def remFive : Fin 10 → List ℕ :=
  ![[],[2],[2,2],[3],[3,2],[3,2,2],[4],[4,2],[4,2,2],[4,3]]

theorem rem_four_ok (i : Fin 6) :
    carry (remFour i)=2*i.val ∧
      (∀ g ∈ remFour i,2 ≤ g ∧ g ≤ 4) ∧
      3*(remFour i).sum ≤ 2*i.val+11 := by
  fin_cases i <;> simp [remFour,carry]

theorem rem_five_ok (i : Fin 10) :
    carry (remFive i)=2*i.val ∧
      (∀ g ∈ remFive i,2 ≤ g ∧ g ≤ 5) ∧
      4*(remFive i).sum ≤ 2*i.val+18 := by
  fin_cases i <;> simp [remFive,carry]

/-- Every even carry has a literal group list of sizes at most four.
The cost is bounded by the exact remainder budget in the paper. -/
theorem pack_four (S : ℕ) (hS : S%2=0) :
    ∃ gs : List ℕ,carry gs=S ∧ (∀ g ∈ gs,2 ≤ g ∧ g ≤ 4) ∧
      3*gs.sum ≤ S+11 := by
  let i : Fin 6 := ⟨(S%12)/2,by omega⟩
  have H : S=12*(S/12)+2*i.val := by dsimp [i]; omega
  obtain ⟨hc,hg,hb⟩ := rem_four_ok i
  refine ⟨List.replicate (S/12) 4++remFour i,?_,?_,?_⟩
  · rw [carry_append,carry_replicate,hc]
    omega
  · intro g hg'
    rcases List.mem_append.mp hg' with hh|hh
    · have he := List.eq_of_mem_replicate hh
      omega
    · exact hg g hh
  · rw [List.sum_append_nat,List.sum_replicate_nat]
    omega

/-- The corresponding exact size-five packing, including all ten
even residues modulo twenty. -/
theorem pack_five (S : ℕ) (hS : S%2=0) :
    ∃ gs : List ℕ,carry gs=S ∧ (∀ g ∈ gs,2 ≤ g ∧ g ≤ 5) ∧
      4*gs.sum ≤ S+18 := by
  let i : Fin 10 := ⟨(S%20)/2,by omega⟩
  have H : S=20*(S/20)+2*i.val := by dsimp [i]; omega
  obtain ⟨hc,hg,hb⟩ := rem_five_ok i
  refine ⟨List.replicate (S/20) 5++remFive i,?_,?_,?_⟩
  · rw [carry_append,carry_replicate,hc]
    omega
  · intro g hg'
    rcases List.mem_append.mp hg' with hh|hh
    · have he := List.eq_of_mem_replicate hh
      omega
    · exact hg g hh
  · rw [List.sum_append_nat,List.sum_replicate_nat]
    omega

theorem pack_two (S : ℕ) (hS : S%2=0) :
    ∃ gs : List ℕ,carry gs=S ∧ (∀ g ∈ gs,g=2) ∧ gs.sum=S := by
  refine ⟨List.replicate (S/2) 2,?_,?_,?_⟩
  · rw [carry_replicate]
    omega
  · intro g hg
    exact List.eq_of_mem_replicate hg
  · rw [List.sum_replicate_nat]
    omega

/-- Exact floor carry used before the terminal group. The possible
extra parity unit is explicit. -/
theorem fixed_carry (L v b eps : ℕ) (hL : 0 < L) (he : eps ≤ 1) :
    let N := b*v/L
    let S := b*v%L+eps
    S+L*N=b*v+eps ∧ S ≤ L := by
  dsimp only
  have H := Nat.mod_add_div (b*v) L
  constructor
  · omega
  · have H := Nat.mod_lt (b*v) hL
    omega

/-- The parity correction produces an even carry in both the all-even
and the triple-plus-pairs allocations. -/
theorem carry_parity (L v b eps : ℕ) (hL : L%2=0)
    (he : eps=(b*v)%2) : (b*v%L+eps)%2=0 := by
  have hd : 2 ∣ L := ⟨L/2,by omega⟩
  rw [Nat.add_mod,Nat.mod_mod_of_dvd _ hd,he]
  omega

/-- The exact transition identity for variable nondecreasing slack.
No local rank condition is implicit in this arithmetic identity. -/
theorem transition (b d v L N k c₀ c₁ S₀ S₁ : ℤ)
    (h₀ : S₀=b*v-N*L+c₀)
    (h₁ : S₁=(b+d)*v-(N+k)*L+c₁) :
    d*v-k*L+S₀=S₁+c₀-c₁ := by
  rw [h₀,h₁]
  ring

/-- Both sides of the actual ceiling, and the trivial total-pair
budget. Retain the original denominator without real approximation. -/
theorem rounding_bounds (a m : ℕ) (ha : 3 ≤ a) (hm : a ≤ m) :
    let L := 2*m-2
    let r := SquareWidthAnchors.expected a m
    r ≤ m*m ∧ a*m*m ≤ (a+L)*r ∧
      (a+L)*r < a*m*m+(a+L) := by
  let L := 2*m-2
  let r := SquareWidthAnchors.expected a m
  change r ≤ m*m ∧ a*m*m ≤ (a+L)*r ∧ (a+L)*r < a*m*m+(a+L)
  have hD : 0 < a+L := by omega
  have hden : a+m+m-2=a+L := by dsimp [L]; omega
  have hR : r=a*m*m ⌈/⌉ (a+L) := by
    dsimp [r,SquareWidthAnchors.expected]
    rw [hden]
  have hlow : a*m*m ≤ (a+L)*r := by
    rw [hR]
    exact (ceilDiv_le_iff_le_mul hD).mp le_rfl
  have hcap : r ≤ m*m := by
    rw [hR]
    apply (ceilDiv_le_iff_le_mul hD).mpr
    calc
      _ = a*(m*m) := by ring
      _ ≤ (a+L)*(m*m) := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have hr : 0 < r := by
    by_contra! hz
    have hrz : r=0 := by omega
    rw [hrz,mul_zero] at hlow
    have hp : 0 < a*m*m := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    omega
  have hs : (a+L)*(r-1) < a*m*m := by
    by_contra! hn
    have hh : r ≤ r-1 := by
      rw [hR] at ⊢
      exact (ceilDiv_le_iff_le_mul hD).mpr (by simpa only [← hR] using hn)
    omega
  have heq : (a+L)*r=(a+L)*(r-1)+(a+L) := by
    calc
      _ = (a+L)*((r-1)+1) := by rw [show r-1+1=r by omega]
      _ = _ := by ring
  exact ⟨hcap,hlow,by rw [heq]; omega⟩

/-- The exact slack interval and its parity are those of the original
critical rank, not an enlarged point count. -/
theorem slack_bounds (a m : ℕ) (ha : 3 ≤ a) (hm : a ≤ m) :
    let L := 2*m-2
    let r := SquareWidthAnchors.expected a m
    let v := m*m-r
    let S := r*L-a*v
    a*v ≤ r*L ∧ S < a+L ∧ S%2=(a*v)%2 := by
  let L := 2*m-2
  let r := SquareWidthAnchors.expected a m
  let v := m*m-r
  let S := r*L-a*v
  change a*v ≤ r*L ∧ S < a+L ∧ S%2=(a*v)%2
  obtain ⟨hcap,hlow,hhigh⟩ := rounding_bounds a m ha hm
  change r ≤ m*m at hcap
  change a*m*m ≤ (a+L)*r at hlow
  change (a+L)*r < a*m*m+(a+L) at hhigh
  have hsum : a*v+a*r=a*m*m := by
    dsimp [v]
    rw [← Nat.mul_add,Nat.sub_add_cancel hcap]
    ring
  have heq : (a+L)*r=a*r+r*L := by ring
  rw [heq,← hsum] at hlow hhigh
  have hv : a*v ≤ r*L := by omega
  have hS : S+a*v=r*L := Nat.sub_add_cancel hv
  have hmodL : L%2=0 := by dsimp [L]; omega
  have hmod : (r*L)%2=0 := by rw [Nat.mul_mod,hmodL,mul_zero,Nat.zero_mod]
  have hh := congrArg (fun n : ℕ => n%2) hS
  change (S+a*v)%2=(r*L)%2 at hh
  rw [Nat.add_mod,hmod] at hh
  exact ⟨hv,by omega,by omega⟩

/-- A quadratic with nonnegative leading coefficient and derivative
at the initial endpoint is nondecreasing to its right. -/
theorem quadratic_nonneg (A B C T x : ℚ)
    (hA : 0 ≤ A) (hD : 0 ≤ 2*A*T+B)
    (hC : 0 ≤ A*T^2+B*T+C) (hx : T ≤ x) :
    0 ≤ A*x^2+B*x+C := by
  calc
    0 ≤ (A*T^2+B*T+C)+(x-T)*(2*A*T+B)+A*(x-T)^2 :=
      add_nonneg (add_nonneg hC (mul_nonneg (sub_nonneg.mpr hx) hD))
        (mul_nonneg hA (sq_nonneg _))
    _ = _ := by ring

/-- Even far-width regime (A): the pair scalar gate and the h=6
closed structured-minrank gate. -/
theorem even_far_pair (a m u E : ℚ)
    (ha : 22 ≤ a) (hm : 2*a ≤ m) (hu0 : 0 ≤ u) (hu : u ≤ a/2)
    (hE : (2*a/5-5/3)*m-3 ≤ E) :
    (u+4)^2-4 ≤ E ∧ 6*(m+u)-27 ≤ E := by
  have h1 := quadratic_nonneg (11/20) (-22/3) (-15) 22 a
    (by norm_num) (by norm_num) (by norm_num) ha
  have h2 := quadratic_nonneg (4/5) (-55/3) 24 22 a
    (by norm_num) (by norm_num) (by norm_num) ha
  have hm1 := mul_nonneg (show 0 ≤ 2*a/5-5/3 by linarith)
    (sub_nonneg.mpr hm)
  have hm2 := mul_nonneg (show 0 ≤ 2*a/5-23/3 by linarith)
    (sub_nonneg.mpr hm)
  have hs := mul_nonneg (sub_nonneg.mpr hu)
    (show 0 ≤ a/2+u+8 by linarith)
  constructor
  · nlinarith only [hE,h1,hm1,hs]
  · nlinarith only [hE,h2,hm2,hu]

/-- Even near-width regime (B): the size-five scalar gate and h=8
structured-minrank gate. -/
theorem even_near_pair (a m u E : ℚ)
    (ha : 40 ≤ a) (hm : a ≤ m) (hu0 : 0 ≤ u)
    (hu : u ≤ 2*a/5+3/5) (hE : (a/3-3/2)*m-4 ≤ E) :
    (u+5)^2-5 ≤ E ∧ 8*(m+u)-48 ≤ E := by
  have h1 := quadratic_nonneg (13/75) (-299/50) (-759/25) 40 a
    (by norm_num) (by norm_num) (by norm_num) ha
  have h2 := quadratic_nonneg (1/3) (-127/10) (196/5) 40 a
    (by norm_num) (by norm_num) (by norm_num) ha
  have hm1 := mul_nonneg (show 0 ≤ a/3-3/2 by linarith)
    (sub_nonneg.mpr hm)
  have hm2 := mul_nonneg (show 0 ≤ a/3-19/2 by linarith)
    (sub_nonneg.mpr hm)
  have hs := mul_nonneg (sub_nonneg.mpr hu)
    (show 0 ≤ 2*a/5+3/5+u+10 by linarith)
  constructor
  · nlinarith only [hE,h1,hm1,hs]
  · nlinarith only [hE,h2,hm2,hu]

/-- Odd far-width regime: the paper's stronger h=7 pair bound
and its exact scalar gate, for all real/rational widths in range. -/
theorem odd_far_pair (a m u E : ℚ)
    (ha : 27 ≤ a) (hm : 2*a ≤ m) (hu0 : 0 ≤ u)
    (hu : u ≤ (a-1)/2) (hE : (2*a/5-5/3)*m-3 ≤ E) :
    (u+4)^2-4 ≤ E ∧ 7*(m+u) ≤ E := by
  have h1 := quadratic_nonneg (11/20) (-41/6) (-45/4) 27 a
    (by norm_num) (by norm_num) (by norm_num) ha
  have h2 := quadratic_nonneg (4/5) (-125/6) (1/2) 27 a
    (by norm_num) (by norm_num) (by norm_num) ha
  have hm1 := mul_nonneg (show 0 ≤ 2*a/5-5/3 by linarith)
    (sub_nonneg.mpr hm)
  have hm2 := mul_nonneg (show 0 ≤ 2*a/5-26/3 by linarith)
    (sub_nonneg.mpr hm)
  have hs := mul_nonneg (sub_nonneg.mpr hu)
    (show 0 ≤ (a-1)/2+u+8 by linarith)
  constructor
  · nlinarith only [hE,h1,hm1,hs]
  · nlinarith only [hE,h2,hm2,hu]

/-- Odd near-width regime, including the sharp a=39 endpoint. -/
theorem odd_near_pair (a m u E : ℚ)
    (ha : 39 ≤ a) (hm : a ≤ m) (hu0 : 0 ≤ u)
    (hu : u ≤ 2*a/5+3/5) (hE : (a/3-3/2)*m-4 ≤ E) :
    (u+5)^2-5 ≤ E ∧ 9*(m+u)-61 ≤ E := by
  have h1 := quadratic_nonneg (13/75) (-299/50) (-759/25) 39 a
    (by norm_num) (by norm_num) (by norm_num) ha
  have h2 := quadratic_nonneg (1/3) (-141/10) 48 39 a
    (by norm_num) (by norm_num) (by norm_num) ha
  have hm1 := mul_nonneg (show 0 ≤ a/3-3/2 by linarith)
    (sub_nonneg.mpr hm)
  have hm2 := mul_nonneg (show 0 ≤ a/3-21/2 by linarith)
    (sub_nonneg.mpr hm)
  have hs := mul_nonneg (sub_nonneg.mpr hu)
    (show 0 ≤ 2*a/5+3/5+u+10 by linarith)
  have hu' : u ≤ 2*a/5+1 := by linarith
  constructor
  · nlinarith only [hE,h1,hm1,hs]
  · nlinarith only [hE,h2,hm2,hu']

/-- Actual triple minrank budget at large widths, h=8. -/
theorem odd_far_triple (a m r₀ : ℚ)
    (ha : 27 ≤ a) (hm : 2*a ≤ m)
    (hr : 2*a*m/5-2*m/3-3 ≤ r₀) :
    3*m+2 ≤ r₀ ∧ 18*m-82 ≤ 2*(r₀-m) := by
  have H := mul_nonneg (show 0 ≤ a-27 by linarith)
    (show 0 ≤ m by linarith)
  have hm' : 54 ≤ m := by linarith
  constructor <;> nlinarith only [hr,H,hm']

/-- Actual triple minrank budget at near widths, h=10. -/
theorem odd_near_triple (a m r₀ : ℚ)
    (ha : 39 ≤ a) (hm : a ≤ m)
    (hr : a*m/3-m/2-4 ≤ r₀) :
    3*m+2 ≤ r₀ ∧ 22*m-122 ≤ 2*(r₀-m) := by
  have H := mul_nonneg (show 0 ≤ a-39 by linarith)
    (show 0 ≤ m by linarith)
  have hm' : 39 ≤ m := by linarith
  constructor <;> nlinarith only [hr,H,hm']

/-- The fixed even axes 16,18,20 at their exact analytic thresholds,
as in case (C) of the paper. -/
theorem even_middle_pair (a m u E : ℚ)
    (ha : (a=16 ∧ 240 ≤ m) ∨ (a=18 ∧ 77 ≤ m) ∨ (a=20 ∧ 54 ≤ m))
    (hu0 : 0 ≤ u) (hu : u ≤ a/2)
    (hE : (a/2-5/3)*m-a*(a-2)/4-3 ≤ E) :
    (u+4)^2-4 ≤ E ∧ 6*(m+u)-27 ≤ E := by
  have hs := mul_nonneg (sub_nonneg.mpr hu)
    (show 0 ≤ a/2+u+8 by rcases ha with h|h|h <;> rcases h with ⟨rfl,_⟩ <;> linarith)
  rcases ha with ⟨rfl,hm⟩|⟨rfl,hm⟩|⟨rfl,hm⟩
  · constructor <;> nlinarith only [hE,hs,hu,hm]
  · constructor <;> nlinarith only [hE,hs,hu,hm]
  · constructor <;> nlinarith only [hE,hs,hu,hm]

/-- Fixed even-axis size-two tail (D), with no upper bound on d or m. -/
theorem even_tail_pair (d m u E : ℚ)
    (hd : 3 ≤ d) (hm : 4*d^3+4*d^2+4*d+10 ≤ m)
    (hu0 : 0 ≤ u) (hu : u ≤ d)
    (hE : d*m-d^2-2*d^3+2*d ≤ E) :
    (u+2)^2-2 ≤ E ∧ 2*(m+d)-3 ≤ E := by
  have hd0 : 0 ≤ d := by linarith
  have hcube := mul_nonneg hd0 (sq_nonneg d)
  have hm0 : 0 ≤ m := by nlinarith only [hm,hcube,sq_nonneg d,hd]
  have h1 := mul_nonneg (show 0 ≤ d-1 by linarith) hm0
  have h2 := mul_nonneg (show 0 ≤ d-3 by linarith) hm0
  have hs := mul_nonneg (sub_nonneg.mpr hu)
    (show 0 ≤ d+u+4 by linarith)
  constructor
  · nlinarith only [hE,hm,h1,hs,hcube,sq_nonneg d,hd]
  · nlinarith only [hE,hm,h2,hs,hcube,sq_nonneg d,hd]


end ResearchVerification.Friedland.SquareGroupedArithmetic

end

-- ResearchVerification.Friedland.SquareH2.PartialNormalizedAmbient
section



/-! Partial own-mark normalization. Use the existing checked
full-basis normalization, but lift the ambient polynomial only from
the ACTUAL k marked radial pairs plus E external pairs. The other
m-k basis columns are auxiliary invertible-coordinate choices:
no radial equation is imposed there. Hence the exact budget is k+E,
not m+E and not E alone.

This eliminates the need for a separate shared-factor exceptional
stratum in grouped square pair blocks whenever the original total
point count is at least 3m and at most m points are withheld. -/

namespace ResearchVerification.Friedland.SquareH2.PartialNormalizedAmbient

open Matrix MvPolynomial NormalizedAmbientMinrank
open scoped Nat BigOperators

variable {m E k : ℕ}

def extend (e : Fin k ↪ Fin m) :
    (Fin k ⊕ Fin E) × (Fin m ⊕ Fin m) → Full m E :=
  fun p => (Sum.map e id p.1,p.2)

theorem extend_injective (e : Fin k ↪ Fin m) :
    Function.Injective (extend (E:=E) e) := by
  rintro ⟨i,s⟩ ⟨j,t⟩ h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  apply Prod.ext
  · change Sum.map e id i=Sum.map e id j at h1
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        exact congrArg Sum.inl (e.injective (Sum.inl.inj h1))
      | inr j => cases h1
    | inr i =>
      cases j with
      | inl j => cases h1
      | inr j => exact congrArg Sum.inr (Sum.inr.inj h1)
  · exact h2

theorem normalized_open (e : Fin k ↪ Fin m)
    (H : ℕ) (hH : 0 < H) (hm : H ≤ m)
    (hbudget : H*(2*m-H) ≤ k+E) :
    ∃ Q : MvPolynomial (External m E) ℂ,Q ≠ 0 ∧
      ∀ v : External m E → ℂ,eval v Q ≠ 0 →
        ∀ M : Mat m,M.rank ≤ H → (∀ i : Fin k,M (e i) (e i)=0) →
          (∀ r,(∑ i,∑ j,M i j*v (r,.inl i)*v (r,.inr j))=0) → M=0 := by
  classical
  obtain ⟨P₀,hP₀,hgood⟩ := AmbientMinrank.radial_minrank_open
    (J:=Fin m) (C:=Fin m) (R:=Fin k ⊕ Fin E) H hH
    (by simpa only [Fintype.card_fin] using hm)
    (by simpa only [Fintype.card_fin] using hm)
    (by simpa only [Fintype.card_sum,Fintype.card_fin,two_mul] using hbudget)
  let f := extend (E:=E) e
  let P : MvPolynomial (Full m E) ℂ := rename f P₀
  have hP : P ≠ 0 := by
    intro hz
    apply hP₀
    apply rename_injective f (extend_injective e)
    simpa only [P,map_zero] using hz
  let PY := (ownPoly (m:=m) (E:=E) true).det
  let PZ := (ownPoly (m:=m) (E:=E) false).det
  have hprod : P*PY*PZ ≠ 0 :=
    mul_ne_zero (mul_ne_zero hP (own_det_nonzero true)) (own_det_nonzero false)
  have hex : ∃ w : Full m E → ℂ,eval w (P*PY*PZ)≠0 := by
    by_contra! h
    apply hprod
    apply MvPolynomial.funext
    intro w
    rw [h w,map_zero]
  obtain ⟨w,hw⟩ := hex
  rw [map_mul,map_mul] at hw
  have hwP := left_ne_zero_of_mul (left_ne_zero_of_mul hw)
  let Y : Mat m := (ownPoly true).map (eval w)
  let Z : Mat m := (ownPoly false).map (eval w)
  have hY : IsUnit Y.det := isUnit_iff_ne_zero.mpr (by
    change ((ownPoly true).map (eval w)).det ≠ 0
    rw [← own_det_eval]
    exact right_ne_zero_of_mul (left_ne_zero_of_mul hw))
  have hZ : IsUnit Z.det := isUnit_iff_ne_zero.mpr (by
    change ((ownPoly false).map (eval w)).det ≠ 0
    rw [← own_det_eval]
    exact right_ne_zero_of_mul hw)
  let v₀ : External m E → ℂ := fun q => q.2.elim
    (fun i => Y⁻¹.mulVec (fun k => w (.inr q.1,.inl k)) i)
    (fun j => Z⁻¹.mulVec (fun k => w (.inr q.1,.inr k)) j)
  have hjoin : join Y Z v₀=w := by
    funext q
    rcases q with ⟨k|r,i|j⟩
    · simp [join,Y,ownPoly,side,Matrix.map_apply]
    · simp [join,Z,ownPoly,side,Matrix.map_apply]
    · change Y.mulVec (Y⁻¹.mulVec (fun k => w (.inr r,.inl k))) i=_
      rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv Y hY,Matrix.one_mulVec]
    · change Z.mulVec (Z⁻¹.mulVec (fun k => w (.inr r,.inr k))) j=_
      rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv Z hZ,Matrix.one_mulVec]
  have hQ : pull Y Z P ≠ 0 := by
    intro hz
    have he := pull_eval Y Z P v₀
    rw [hz,map_zero,hjoin] at he
    exact hwP he.symm
  refine ⟨pull Y Z P,hQ,?_⟩
  intro v hv M hr hd hrad
  rw [pull_eval] at hv
  let A : Mat m := Y.transpose⁻¹*M*Z⁻¹
  have hA : A.rank ≤ H :=
    (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans hr)
  have hYt : IsUnit Y.transpose.det := by simpa only [Matrix.det_transpose] using hY
  have hAZ : A*Z=Y.transpose⁻¹*M := by
    change (Y.transpose⁻¹*M)*Z⁻¹*Z=_
    rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul Z hZ,Matrix.mul_one]
  have hT : Y.transpose*A*Z=M := by
    rw [Matrix.mul_assoc,hAZ,Matrix.mul_nonsing_inv_cancel_left _ _ hYt]
  have hv₀ : eval (join Y Z v ∘ f) P₀ ≠ 0 := by
    simpa only [P,eval_rename] using hv
  have hradA (r : Fin k ⊕ Fin E) :
      (∑ i,∑ j,A i j*(join Y Z v ∘ f) (r,.inl i)*
        (join Y Z v ∘ f) (r,.inr j))=0 := by
    rw [← bilinear_eq_sum]
    cases r with
    | inl i =>
      change bilinear A (fun j => Y j (e i)) (fun j => Z j (e i))=0
      rw [← basis_image Y (e i),← basis_image Z (e i),
        bilinear_transport A Y Z M hT,bilinear_basis]
      exact hd i
    | inr i =>
      change bilinear A (Y.mulVec (fun j => v (i,.inl j)))
        (Z.mulVec (fun j => v (i,.inr j)))=0
      rw [bilinear_transport A Y Z M hT,bilinear_eq_sum]
      exact hrad i
  have hzero := hgood (join Y Z v ∘ f) hv₀ A hA hradA
  rw [hzero,Matrix.mul_zero,Matrix.zero_mul] at hT
  exact hT.symm

/-- The original critical count is at least 3m for every square
format with a>=8. The only m<9 case is the literal 8-cube. -/
theorem expected_ge_three (a m : ℕ) (ha : 8 ≤ a) (hm : a ≤ m) :
    3*m ≤ SquareWidthAnchors.expected a m := by
  by_cases h8 : m=8
  · have he : a=8 := by omega
    subst a
    subst m
    decide
  have hm9 : 9 ≤ m := by omega
  have hprod : 3*(a+(2*m-2)) ≤ a*m := by
    obtain ⟨b,hb⟩ : ∃ b : ℕ,a=b+8 := ⟨a-8,by omega⟩
    obtain ⟨d,hd⟩ : ∃ d : ℕ,m=d+9 := ⟨m-9,by omega⟩
    rw [hb,hd]
    rw [show b+8+(2*(d+9)-2)=b+2*d+24 by omega]
    calc
      _ ≤ 3*(b+2*d+24)+(b*d+6*b+2*d) := Nat.le_add_right _ _
      _ = _ := by ring
  have hlow := (SquareGroupedArithmetic.rounding_bounds a m (by omega) hm).2.1
  change a*m*m ≤ (a+(2*m-2))*SquareWidthAnchors.expected a m at hlow
  have H : (a+(2*m-2))*(3*m) ≤ a*m*m := by
    calc
      _ = (3*(a+(2*m-2)))*m := by ring
      _ ≤ _ := Nat.mul_le_mul_right m hprod
  by_contra! hn
  exact (not_lt_of_ge (H.trans hlow))
    (Nat.mul_lt_mul_of_pos_left hn (by omega))

/-- In every admissible grouped pair block, the total count after
withholding B labels is sufficient for ambient rank-one exclusion.
The own k labels may be normalized without being discarded. -/
theorem total_pair_budget (a m B k : ℕ) (ha : 8 ≤ a) (hm : a ≤ m)
    (hB : B ≤ m) (hk : k ≤ m) :
    let r := SquareWidthAnchors.expected a m
    let E := r-B-k
    k+E=r-B ∧ 2*m-1 ≤ k+E := by
  have H := expected_ge_three a m ha hm
  dsimp only
  omega


end ResearchVerification.Friedland.SquareH2.PartialNormalizedAmbient

end

-- ResearchVerification.Friedland.SquareH2.PairPartialAmbient
section



/-! The exact total-pair scalar gate on normalized pair blocks.
Only k actual marked diagonal equations are used. The extra m-k
columns in the partial normalization are auxiliary basis choices,
not additional radial pairs. The intrinsic minimum contraction
rank follows by combining this with the checked sparse
first-rank-one exclusion on the same external coordinates. -/

namespace ResearchVerification.Friedland.SquareH2.PairPartialAmbient

open Matrix MvPolynomial PairOwnConormal PairLocalMinrank
open scoped BigOperators Classical

variable {I U R : Type} [Fintype I] [Fintype U] [Fintype R]

noncomputable def axisCode : Axis I U ≃ Fin (Fintype.card (Axis I U)) :=
  Fintype.equivFin _

noncomputable def markedCode : Fin (Fintype.card I) ↪ Fin (Fintype.card (Axis I U)) :=
  ⟨fun i => axisCode (U:=U) (.inl ((Fintype.equivFin I).symm i)),
    fun _i _j H => (Fintype.equivFin I).symm.injective
      (Sum.inl.inj ((axisCode (U:=U)).injective H))⟩

noncomputable def varsCode :
    NormalizedAmbientMinrank.External (Fintype.card (Axis I U)) (Fintype.card R)
      ≃ Points I U R :=
  (Fintype.equivFin R).symm.prodCongr
    ((axisCode (I:=I) (U:=U)).symm.sumCongr (axisCode (I:=I) (U:=U)).symm)

/-- The original tensor radial variables have a nonzero polynomial
open on which every contraction of rank at most H is zero,
using the total count k+E. -/
theorem scalar_open (t : I → ℂ) (H : ℕ)
    (hH : 0 < H) (hm : H ≤ Fintype.card (Axis I U))
    (hbudget : H*(2*Fintype.card (Axis I U)-H) ≤ Fintype.card I+Fintype.card R) :
    ∃ Q : MvPolynomial (Points I U R) ℂ,Q ≠ 0 ∧
      ∀ v : Points I U R → ℂ,eval v Q ≠ 0 →
        ∀ F : Tensor I U,Conditions t F → Radial v F →
          ∀ a : Fin 2 → ℂ,(contraction F a).rank ≤ H → contraction F a=0 := by
  classical
  obtain ⟨P,hP,hgood⟩ := PartialNormalizedAmbient.normalized_open
    (E:=Fintype.card R) (markedCode (I:=I) (U:=U)) H hH hm hbudget
  let V := varsCode (I:=I) (U:=U) (R:=R)
  let e := axisCode (I:=I) (U:=U)
  let r := Fintype.equivFin R
  have hQ : rename V P ≠ 0 := by
    intro hz
    apply hP
    apply rename_injective V V.injective
    simpa only [map_zero] using hz
  refine ⟨rename V P,hQ,?_⟩
  intro v hv F hF hr a hRank
  rw [eval_rename] at hv
  let M := contraction F a
  let N := M.submatrix e.symm e.symm
  have hN : N.rank ≤ H := by
    rw [Matrix.rank_submatrix]
    exact hRank
  have hd (i : Fin (Fintype.card I)) :
      N (markedCode (I:=I) (U:=U) i) (markedCode (I:=I) (U:=U) i)=0 := by
    change M (e.symm (e (.inl ((Fintype.equivFin I).symm i))))
      (e.symm (e (.inl ((Fintype.equivFin I).symm i))))=0
    simp only [Equiv.symm_apply_apply]
    change (∑ l,a l*F (l,.inl ((Fintype.equivFin I).symm i),
      .inl ((Fintype.equivFin I).symm i)))=0
    simp [hF.1]
  have hrad (i : Fin (Fintype.card R)) :
      (∑ j,∑ k,N j k*(v ∘ V) (i,.inl j)*(v ∘ V) (i,.inr k))=0 := by
    change (∑ j,∑ k,M (e.symm j) (e.symm k)*
      v (r.symm i,.inl (e.symm j))*v (r.symm i,.inr (e.symm k)))=0
    calc
      _ = ∑ j,∑ k : Axis I U,M (e.symm j) k*
          v (r.symm i,.inl (e.symm j))*v (r.symm i,.inr k) := by
        apply Finset.sum_congr rfl
        intro j _
        exact e.symm.sum_comp (fun k => M (e.symm j) k*
          v (r.symm i,.inl (e.symm j))*v (r.symm i,.inr k))
      _ = ∑ j : Axis I U,∑ k : Axis I U,M j k*
          v (r.symm i,.inl j)*v (r.symm i,.inr k) :=
        e.symm.sum_comp (fun j : Axis I U => ∑ k : Axis I U,
          M j k*v (r.symm i,.inl j)*v (r.symm i,.inr k))
      _ = 0 := contraction_radial F v hr a (r.symm i)
  have hz := hgood (v ∘ V) hv N hN hd hrad
  ext i j
  have h := congrFun (congrFun hz (e i)) (e j)
  change M (e.symm (e i)) (e.symm (e j))=0 at h
  simpa only [Equiv.symm_apply_apply,Matrix.zero_apply] using h

/-- Exact common-open minrank on the local pair kernel, using the
total number of radial pairs rather than the number of external
ones alone. This suffices for the verified projective corank
argument; it does not assert the global schedule exists. -/
theorem minrank_open (t : I → ℂ)
    (hm : 2 ≤ Fintype.card (Axis I U))
    (hbudget : Fintype.card (Axis I U)+Fintype.card (Axis I U)-1 ≤
      Fintype.card I+Fintype.card R)
    (hs : ∀ g : Option I,Nat.card (PairRankOneExclusion.Support (U:=U) t g) ≤ Fintype.card R) :
    ∃ Q : MvPolynomial (Points I U R) ℂ,Q ≠ 0 ∧
      ∀ v : Points I U R → ℂ,eval v Q ≠ 0 →
        ∀ F : Tensor I U,Conditions t F → Radial v F → F ≠ 0 →
          MultiRadialSelection.Minrank (fun l i j => F (l,i,j)) := by
  obtain ⟨A,hA,ha⟩ := scalar_open (U:=U) (R:=R) t 1 (by omega) (by omega)
    (by simpa only [one_mul,two_mul] using hbudget)
  obtain ⟨B,hB,hb⟩ := PairLocalMinrank.rank_one_open (U:=U) (R:=R) t hs
  refine ⟨A*B,mul_ne_zero hA hB,?_⟩
  intro v hv F hF hr hn a hdir
  rw [map_mul] at hv
  have he : MultiRadialSelection.combination (fun l i j => F (l,i,j)) a =
      (contraction F a).transpose := rfl
  rw [he,Matrix.rank_transpose]
  by_contra! h
  have hz := ha v (left_ne_zero_of_mul hv) F hF hr a (by omega)
  exact hn (hb v (right_ne_zero_of_mul hv) F hF hr a hdir hz)


end ResearchVerification.Friedland.SquareH2.PairPartialAmbient

end

-- ResearchVerification.Friedland.SquareH2.PairCorankTotalBudget
section



/-! Reuse the already checked projective injection and rank-nullity
proof verbatim, with only its minrank input replaced by the partial
marked ambient gate. This discharges exact local pair corank for the
original total count k+E and the exact sparse carrier budget.
In grouped square schedules a>=8, B<=m, k<=m, the total condition
is automatic by PartialNormalizedAmbient.total_pair_budget.
There is no additional ambient-external count hypothesis, no
classification of exceptional common factors and no extra point. -/

namespace ResearchVerification.Friedland.SquareH2.PairLocalCorank

open PairOwnConormal PairLocalMinrank ProjectiveLinearRadial MvPolynomial
open scoped BigOperators

variable {I U R K : Type} [Fintype I] [Fintype U] [Fintype R] [Fintype K]

theorem injection_open_total (t : I → ℂ) (B : Coefficients K I U)
    (hc : ∀ k,Conditions t (basisTensor B k))
    (hi : LinearIndependent ℂ (basisTensor B))
    (hm : 2 ≤ Fintype.card (Axis I U))
    (hamb : Fintype.card (Axis I U)+Fintype.card (Axis I U)-1 ≤
      Fintype.card I+Fintype.card R)
    (hs : ∀ g : Option I,Nat.card (PairRankOneExclusion.Support (U:=U) t g) ≤ Fintype.card R)
    (hN : Fintype.card K ≤ Fintype.card R*2) :
    ∃ Q : MvPolynomial (Points I U R) ℂ,Q ≠ 0 ∧
      ∀ v : Points I U R → ℂ,eval v Q ≠ 0 →
        Function.Injective (evaluation B v).mulVec := by
  obtain ⟨A,hA,hmin⟩ := PairPartialAmbient.minrank_open (R:=R) t hm hamb hs
  obtain ⟨P,hP,hdet⟩ := projective_open (R:=R) B hm hm hN
  refine ⟨A*P,mul_ne_zero hA hP,?_⟩
  intro v hv
  rw [map_mul] at hv
  have hzero (f : K → ℂ) (hf : (evaluation B v).mulVec f=0) : f=0 := by
    by_contra hn
    have hr := radial_of_zero B v f hf
    have hF := tensor_conditions t B hc f
    have hne := tensor_nonzero B hi f hn
    have hM := hmin v (left_ne_zero_of_mul hv) (tensor B f) hF hr hne
    have he : (fun l i j => tensor B f (l,i,j))=value B f := by
      funext l i j
      exact tensor_apply B f l i j
    rw [he] at hM
    exact hn (hdet v (right_ne_zero_of_mul hv) f hM (actual_radial B v f hr))
  change Function.Injective (evaluation B v).mulVecLin
  apply LinearMap.ker_eq_bot.mp
  exact LinearMap.ker_eq_bot'.mpr hzero

/-- The sharp rank permitted by dimensions in this sufficient
minrank regime. Select actual independent basis vectors, rather
than pretending the radial equations are all independent. -/
theorem rank_open_total (t : I → ℂ) (B : Coefficients K I U)
    (hc : ∀ k,Conditions t (basisTensor B k))
    (hi : LinearIndependent ℂ (basisTensor B))
    (hm : 2 ≤ Fintype.card (Axis I U))
    (hamb : Fintype.card (Axis I U)+Fintype.card (Axis I U)-1 ≤
      Fintype.card I+Fintype.card R)
    (hs : ∀ g : Option I,Nat.card (PairRankOneExclusion.Support (U:=U) t g) ≤ Fintype.card R) :
    ∃ Q : MvPolynomial (Points I U R) ℂ,Q ≠ 0 ∧
      ∀ v : Points I U R → ℂ,eval v Q ≠ 0 →
        (evaluation B v).rank=min (Fintype.card K) (2*Fintype.card R) := by
  classical
  let h := min (Fintype.card K) (2*Fintype.card R)
  let e : Fin h ↪ K := ⟨fun i => (Fintype.equivFin K).symm
    (Fin.castLE (Nat.min_le_left _ _) i),
    fun i j H => Fin.ext (congrArg (fun a : Fin (Fintype.card K) => a.val)
      ((Fintype.equivFin K).symm.injective H))⟩
  let D : Coefficients (Fin h) I U := fun k => B (e k)
  have hc' (k : Fin h) : Conditions t (basisTensor D k) := hc (e k)
  have hi' : LinearIndependent ℂ (basisTensor D) := hi.comp e e.injective
  obtain ⟨Q,hQ,hgood⟩ := injection_open_total (R:=R) t D hc' hi' hm hamb hs (by
    rw [Fintype.card_fin]
    exact (Nat.min_le_right _ _).trans_eq (Nat.mul_comm _ _))
  refine ⟨Q,hQ,?_⟩
  intro v hv
  have he : evaluation D v=(evaluation B v).submatrix id e := by
    ext r k
    rfl
  have hr : (evaluation D v).rank=h := by
    change Module.finrank ℂ (LinearMap.range (evaluation D v).mulVecLin)=h
    rw [LinearMap.finrank_range_of_inj (hgood v hv),
      Module.finrank_pi,Fintype.card_fin]
  apply le_antisymm
  · apply le_min (Matrix.rank_le_card_width _)
    simpa only [Fintype.card_prod,Fintype.card_fin,mul_comm] using
      Matrix.rank_le_card_height (evaluation B v)
  · change h≤(evaluation B v).rank
    rw [he] at hr
    rw [← hr]
    exact Matrix.rank_submatrix_le _ _ _


end ResearchVerification.Friedland.SquareH2.PairLocalCorank

namespace ResearchVerification.Friedland.SquareH2.PairExactCorank

open PairOwnConormal PairLocalMinrank PairLocalCorank MvPolynomial
open scoped BigOperators

variable {I U R : Type} [Fintype I] [Fintype U] [Fintype R]

theorem corank_open_total (t : I → ℂ) (G : ℕ)
    (hm : 2 ≤ Fintype.card (Axis I U))
    (hamb : Fintype.card (Axis I U)+Fintype.card (Axis I U)-1 ≤
      Fintype.card I+Fintype.card R)
    (hgroup : ∀ g : Option I,Nat.card (PairSupportCardinality.Group t g) ≤ G)
    (hbudget : (Fintype.card U+G)^2-G ≤ Fintype.card R) :
    ∃ Q : MvPolynomial (Points I U R) ℂ,Q ≠ 0 ∧
      ∀ v : Points I U R → ℂ,eval v Q ≠ 0 →
        Module.finrank ℂ (LinearMap.ker (radialMap t v))=
          2*Fintype.card U*Fintype.card U+2*Fintype.card I*Fintype.card U+
            Nat.card (Same t)-2*Fintype.card R := by
  classical
  have hs (g : Option I) :
      Nat.card (PairRankOneExclusion.Support (U:=U) t g) ≤ Fintype.card R := by
    rw [PairSupportCardinality.support_card]
    exact ((PairSupportCardinality.support_size_monotone
      (Fintype.card U)) (hgroup g)).trans hbudget
  obtain ⟨Q,hQ,hgood⟩ := PairLocalCorank.rank_open_total (R:=R) t (coeffs (U:=U) t)
    (basis_conditions t) (basis_independent t) hm hamb hs
  refine ⟨Q,hQ,?_⟩
  intro v hv
  have hr := hgood v hv
  rw [Fintype.card_fin] at hr
  have hr' : Module.finrank ℂ (LinearMap.range (radialMap t v))=
      min (Module.finrank ℂ (space (U:=U) t)) (2*Fintype.card R) := by
    rw [range_eq]
    exact hr
  have hk := (radialMap t v).finrank_range_add_finrank_ker
  rw [hr'] at hk
  have hd := PairOwnConormal.finrank_eq (U:=U) t
  rw [← hd]
  omega


end ResearchVerification.Friedland.SquareH2.PairExactCorank

namespace ResearchVerification.Friedland.SquareH2.PairCorankTotalBudget

open PairOwnConormal PairLocalMinrank PairExactCorank MvPolynomial
open scoped BigOperators

/-- The original grouped schedule pair interface: own marks k,
actual outgoing count B, external count r-B-k, and incoming
maximum multiplicity G. All point counts are exact. -/
theorem schedule_corank_open (a m B k G : ℕ)
    (ha : 8 ≤ a) (hm : a ≤ m) (hB : B ≤ m) (hk : k ≤ m)
    (t : Fin k → ℂ)
    (hgroup : ∀ g : Option (Fin k),Nat.card (PairSupportCardinality.Group t g) ≤ G)
    (hcarrier : (m-k+G)^2-G ≤ SquareWidthAnchors.expected a m-B-k) :
    let E := SquareWidthAnchors.expected a m-B-k
    ∃ Q : MvPolynomial (Points (Fin k) (Fin (m-k)) (Fin E)) ℂ,Q ≠ 0 ∧
      ∀ v : Points (Fin k) (Fin (m-k)) (Fin E) → ℂ,eval v Q ≠ 0 →
        Module.finrank ℂ (LinearMap.ker (radialMap t v))=
          2*(m-k)*(m-k)+2*k*(m-k)+Nat.card (Same t)-2*E := by
  dsimp only
  let E := SquareWidthAnchors.expected a m-B-k
  have hdim : Fintype.card (Axis (Fin k) (Fin (m-k)))=m := by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
    omega
  have hb := (PartialNormalizedAmbient.total_pair_budget a m B k ha hm hB hk).2
  obtain ⟨Q,hQ,hgood⟩ := corank_open_total
    (I:=Fin k) (U:=Fin (m-k)) (R:=Fin E) t G
    (by rw [hdim]; omega)
    (by rw [hdim,Fintype.card_fin,Fintype.card_fin]; omega)
    hgroup (by simpa only [Fintype.card_fin] using hcarrier)
  refine ⟨Q,hQ,?_⟩
  intro v hv
  simpa only [Fintype.card_fin] using hgood v hv


end ResearchVerification.Friedland.SquareH2.PairCorankTotalBudget

end

-- ResearchVerification.Friedland.SquareH2.SharedChartExclusion
section


/-! Shared-parameter finite rational covers for disjoint groups.
This generalizes the already checked MultiRadialIncidence argument.
Each local chart has a common original parameter summand P and its
own private variables. We do not take independent copies of P.
Local codimension bounds therefore add before the single strict
transcendence-degree comparison. -/

namespace ResearchVerification.Friedland.SquareH2.SharedChartExclusion

open MvPolynomial RationalIncidence
open scoped BigOperators

structure Chart (U Q : Type) where
  den : MvPolynomial U ℂ
  num : Q → MvPolynomial U ℂ

def Recovers {U Q : Type} (F : Chart U Q) (x : U → ℂ) (v : Q → ℂ) : Prop :=
  eval x F.den ≠ 0 ∧ ∀ a,eval x (F.num a)=eval x F.den*v a

variable {P R : Type} {W Q : R → Type} {Free : ∀ r,W r → Type}

abbrev Params (P : Type) (Free : ∀ r,W r → Type) (w : ∀ r,W r) :=
  P ⊕ (Σ r,Free r (w r))

def lift (w : ∀ r,W r) (r : R) :
    P ⊕ Free r (w r) → Params P Free w :=
  Sum.elim Sum.inl (fun a => .inr ⟨r,a⟩)

def pack (w : ∀ r,W r) (x : P → ℂ) (u : ∀ r,Free r (w r) → ℂ) :
    Params P Free w → ℂ :=
  Sum.elim x (fun a => u a.1 a.2)

noncomputable def denAt (F : ∀ r (w : W r),Chart (P ⊕ Free r w) (Q r))
    (w : ∀ r,W r) (r : R) : MvPolynomial (Params P Free w) ℂ :=
  rename (lift w r) (F r (w r)).den

noncomputable def numAt (F : ∀ r (w : W r),Chart (P ⊕ Free r w) (Q r))
    (w : ∀ r,W r) (r : R) (a : Q r) : MvPolynomial (Params P Free w) ℂ :=
  rename (lift w r) ((F r (w r)).num a)

noncomputable def den [Fintype R]
    (F : ∀ r (w : W r),Chart (P ⊕ Free r w) (Q r)) (w : ∀ r,W r) :
    MvPolynomial (Params P Free w) ℂ :=
  ∏ r,denAt F w r

noncomputable def otherDen [Fintype R]
    (F : ∀ r (w : W r),Chart (P ⊕ Free r w) (Q r))
    (w : ∀ r,W r) (r : R) : MvPolynomial (Params P Free w) ℂ := by
  classical
  exact ∏ s ∈ Finset.univ.erase r,denAt F w s

noncomputable def output [Fintype R]
    (F : ∀ r (w : W r),Chart (P ⊕ Free r w) (Q r))
    (w : ∀ r,W r) (a : Σ r,Q r) : Localization.Away (den F w) :=
  algebraMap (MvPolynomial (Params P Free w) ℂ) (Localization.Away (den F w))
    (numAt F w a.1 a.2*otherDen F w a.1)*
      IsLocalization.Away.invSelf (den F w)

/-- The actual original parameter value is identical in all local
recoveries. The product denominator is nonzero at the assembled
point and recovers the actual full tuple. -/
theorem recover [Fintype R]
    (F : ∀ r (w : W r),Chart (P ⊕ Free r w) (Q r))
    (w : ∀ r,W r) (x : P → ℂ) (u : ∀ r,Free r (w r) → ℂ)
    (v : ∀ r,Q r → ℂ)
    (hr : ∀ r,Recovers (F r (w r)) (Sum.elim x (u r)) (v r)) :
    ∃ h : eval (pack w x u) (den F w) ≠ 0,
      ∀ a : Σ r,Q r,
        specialize (den F w) (pack w x u) h (output F w a)=v a.1 a.2 := by
  classical
  let t := pack w x u
  let D := den F w
  have hlift (r : R) : t ∘ lift w r=Sum.elim x (u r) := by
    funext a
    cases a <;> rfl
  have hden (r : R) : eval t (denAt F w r) ≠ 0 := by
    simpa only [denAt,eval_rename,hlift] using (hr r).1
  have hnum (r : R) (a : Q r) : eval t (numAt F w r a)=
      eval t (denAt F w r)*v r a := by
    simpa only [numAt,denAt,eval_rename,hlift] using (hr r).2 a
  have hD : eval t D ≠ 0 := by
    change eval t (den F w) ≠ 0
    rw [den,map_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun r _ => hden r)
  refine ⟨hD,?_⟩
  rintro ⟨r,a⟩
  have hp : otherDen F w r*denAt F w r=D := by
    change otherDen F w r*denAt F w r=den F w
    unfold otherDen den
    exact Finset.prod_erase_mul _ _ (Finset.mem_univ r)
  have he := congrArg (eval t) hp
  rw [map_mul] at he
  have hi := congrArg (specialize D t hD)
    (IsLocalization.Away.mul_invSelf (S:=Localization.Away D) D)
  rw [map_mul,ScalarRadialIncidence.specialize_poly,map_one] at hi
  change specialize D t hD
    (algebraMap (MvPolynomial (Params P Free w) ℂ) (Localization.Away D)
      (numAt F w r a*otherDen F w r)*IsLocalization.Away.invSelf D)=_
  rw [map_mul,ScalarRadialIncidence.specialize_poly,map_mul,hnum]
  calc
    _ = v r a*((eval t (otherDen F w r)*eval t (denAt F w r))*
          specialize D t hD (IsLocalization.Away.invSelf D)) := by ring
    _ = _ := by rw [he,hi,mul_one]

theorem card_params [Fintype P] [Fintype R] [∀ r (w : W r),Fintype (Free r w)]
    (w : ∀ r,W r) :
    Fintype.card (Params P Free w)=Fintype.card P+∑ r,Fintype.card (Free r (w r)) := by
  rw [Fintype.card_sum,Fintype.card_sigma]

/-- Generic exclusion for a union of local rational covers whose
private codimensions add. In particular the shared P dimension can
exceed the codimension of any ONE group. Only the total strict
deficit is required. The private chart counts need hold only for
the actual chosen patterns, not all syntactically possible pivots. -/
theorem exclusion [Fintype P] [Fintype R] [∀ r,Fintype (Q r)]
    [∀ r,Finite (W r)] [∀ r (w : W r),Fintype (Free r w)]
    (F : ∀ r (w : W r),Chart (P ⊕ Free r w) (Q r))
    (cost : R → ℕ) (hb : Fintype.card P < ∑ r,cost r) :
    ∃ H : MvPolynomial (Σ r,Q r) ℂ,H ≠ 0 ∧
      ∀ (x : P → ℂ) (v : ∀ r,Q r → ℂ),
        (∀ r,∃ (w : W r) (u : Free r w → ℂ),
          Fintype.card (Free r w)+cost r ≤ Fintype.card (Q r) ∧
            Recovers (F r w) (Sum.elim x u) (v r)) →
        eval (fun a : Σ r,Q r => v a.1 a.2) H=0 := by
  classical
  let K := {w : ∀ r,W r // den F w ≠ 0 ∧
    Fintype.card (Params P Free w) < Fintype.card (Σ r,Q r)}
  let : Fintype K := Fintype.ofFinite _
  let U (w : K) := Params P Free w.val
  let : ∀ w : K,Fintype (U w) := fun w =>
    inferInstanceAs (Fintype (Params P Free w.val))
  obtain ⟨H,hH,hzero⟩ := finite_chart_relation U
    (fun w => den F w.val) (fun w => w.property.1)
    (fun w => output F w.val) (fun w => w.property.2)
  refine ⟨H,hH,?_⟩
  intro x v hv
  choose w u hcard hr using hv
  obtain ⟨hD,hrec⟩ := recover F w x u v hr
  have hd : den F w ≠ 0 := by
    intro hz
    apply hD
    rw [hz,map_zero]
  have hc : Fintype.card (Params P Free w) < Fintype.card (Σ r,Q r) := by
    rw [card_params,Fintype.card_sigma]
    have H : (∑ r,(Fintype.card (Free r (w r))+cost r)) ≤
        ∑ r,Fintype.card (Q r) := Finset.sum_le_sum (fun r _ => hcard r)
    rw [Finset.sum_add_distrib] at H
    omega
  let k : K := ⟨w,hd,hc⟩
  have he := hzero k (pack w x u) hD
  change eval (fun a => specialize (den F w) (pack w x u) hD
    (output F w a)) H=0 at he
  have hv' : (fun a : Σ r,Q r => specialize (den F w) (pack w x u) hD
    (output F w a))=fun a => v a.1 a.2 := funext hrec
  rwa [hv'] at he


end ResearchVerification.Friedland.SquareH2.SharedChartExclusion

end

-- ResearchVerification.Friedland.SquareH2.SharedPairGroups
section



/-! Multiple actual pair groups on the same original polynomial
parameter family. Rearrange each chart into P plus its private
variables. The local coverage retains the prescribed specialization
of P. This gives a single strict deficit K < sum g(g+1), not the
incorrect requirement K < g(g+1) for every individual group. -/

namespace ResearchVerification.Friedland.SquareH2.SharedPairGroups

open MvPolynomial GroupChartComposition
open scoped BigOperators

variable {P I J L R : Type} {h q N p : ℕ}

abbrev Private0 (c : C0 J h q p) :=
  (Fin q × Fin h) ⊕ KernelPivotChart.Outside c

abbrev Private1 (l : Layout L h q) (e : C1 J l N) :=
  (Σ t : Others l.basis,Coeff l t) ⊕
    (Σ t : Others l.basis,KernelPivotChart.Outside (e t))

abbrev Private2 (l : Layout L h q) (v : C2 I l) :=
  Σ t : L,KernelPivotChart.Outside (v t)

abbrev Private (l : Layout L h q) (w : PivotData I J l p N) :=
  Private0 w.1.2 ⊕ (Private1 l w.2.1.2 ⊕ Private2 l w.2.2.2)

/-- Reassociation only: no new independent parameters are added.
The old summand is exactly the original P, not another copy of P. -/
def rearrange (P : Type) (l : Layout L h q) (w : PivotData I J l p N) :
    Params P l w ≃ P ⊕ Private l w :=
  let c := w.1.2
  let e := w.2.1.2
  let v := w.2.2.2
  let E0 : P0 P c ≃ P ⊕ Private0 c :=
    Equiv.sumAssoc P (Fin q × Fin h) (KernelPivotChart.Outside c)
  let E1 : P1 P l c e ≃ P0 P c ⊕ Private1 l e :=
    Equiv.sumAssoc (P0 P c) (Σ t : Others l.basis,Coeff l t)
      (Σ t : Others l.basis,KernelPivotChart.Outside (e t))
  (E1.sumCongr (Equiv.refl (Private2 l v))).trans
    ((Equiv.sumAssoc (P0 P c) (Private1 l e) (Private2 l v)).trans
      ((E0.sumCongr (Equiv.refl (Private1 l e ⊕ Private2 l v))).trans
        (Equiv.sumAssoc P (Private0 c) (Private1 l e ⊕ Private2 l v))))

theorem rearrange_old (l : Layout L h q) (w : PivotData I J l p N) (a : P) :
    rearrange P l w (oldLift l w a)=Sum.inl a := by
  rfl

theorem old_symm (l : Layout L h q) (w : PivotData I J l p N) (a : P) :
    (rearrange P l w).symm (.inl a)=oldLift l w a := by
  apply (rearrange P l w).injective
  rw [Equiv.apply_symm_apply,rearrange_old]

abbrev Free [Fintype L] (w : GroupChartCover.Pattern L I J N p) :=
  Private w.2.2.1 w.2.2.2

noncomputable instance freeFintype [Fintype L] [Fintype I] [Fintype J]
    (w : GroupChartCover.Pattern L I J N p) : Fintype (Free w) := by
  classical
  exact Fintype.ofFinite _

noncomputable def chart [Fintype L] [Fintype I] [Fintype J]
    (A B : I → J → MvPolynomial P ℂ) (w : GroupChartCover.Pattern L I J N p) :
    SharedChartExclusion.Chart (P ⊕ Free w) (L × (J ⊕ I)) :=
  { den := rename (rearrange P w.2.2.1 w.2.2.2) (GroupChartCover.den A B w)
    num := fun a => rename (rearrange P w.2.2.1 w.2.2.2) (GroupChartCover.num A B w a) }

/-- The one-group budget becomes a private-coordinate budget
after subtracting the exact shared summand. -/
theorem private_card [Fintype P] [Fintype L] [Fintype I] [Fintype J]
    (w : GroupChartCover.Pattern L I J N p) :
    Nat.card (GroupChartCover.Param P w)=Fintype.card P+Fintype.card (Free w) := by
  calc
    _ = Nat.card (P ⊕ Free w) := Nat.card_congr (rearrange P w.2.2.1 w.2.2.2)
    _ = _ := by rw [Nat.card_sum]; simp only [Nat.card_eq_fintype_card]

set_option maxHeartbeats 1000000 in
/-- Actual shared local coverage, with the original specialization
held fixed. The codimension estimate does not depend on its size. -/
theorem covers [Fintype P] [Fintype L] [Fintype I] [Fintype J]
    (A B : I → J → MvPolynomial P ℂ) (x : P → ℂ)
    (y : L → J → ℂ) (z : L → I → ℂ)
    (hg : 2 ≤ Fintype.card L)
    (hN : 2*Fintype.card L-1 ≤ N) (hp : Fintype.card L+1 ≤ p)
    (ha : N ≤ Matrix.rank (fun i j => eval x (A i j)))
    (hb : ∀ mu : ℂ,p ≤ Matrix.rank (fun i j => eval x (B i j)-mu*eval x (A i j)))
    (hi : GroupChartCover.Incident (fun i j => eval x (A i j))
      (fun i j => eval x (B i j)) y z) :
    ∃ (w : GroupChartCover.Pattern L I J N p) (t : Free w → ℂ),
      Fintype.card (Free w)+Fintype.card L*(Fintype.card L+1) ≤
        Fintype.card (L × (J ⊕ I)) ∧
      SharedChartExclusion.Recovers (chart A B w) (Sum.elim x t) (actual y z) := by
  classical
  obtain ⟨w,u,hc,hx,hd,hn⟩ := GroupChartCover.covers_shared A B x y z hg hN hp ha hb hi
  let E := rearrange P w.2.2.1 w.2.2.2
  let t : Free w → ℂ := fun b => u (E.symm (.inr b))
  have H : Sum.elim x t ∘ E=u := by
    funext a
    obtain ⟨b,rfl⟩ := E.symm.surjective a
    cases b with
    | inl b =>
      change Sum.elim x t (E (E.symm (.inl b)))=u (E.symm (.inl b))
      rw [E.apply_symm_apply]
      change x b=u (E.symm (.inl b))
      rw [show E.symm (.inl b)=oldLift w.2.2.1 w.2.2.2 b from
        old_symm w.2.2.1 w.2.2.2 b]
      exact (hx b).symm
    | inr b =>
      change Sum.elim x t (E (E.symm (.inr b)))=u (E.symm (.inr b))
      rw [E.apply_symm_apply]
      rfl
  refine ⟨w,t,?_,?_⟩
  · rw [private_card (P:=P) w] at hc
    rw [Fintype.card_prod,Fintype.card_sum]
    omega
  · constructor
    · simpa only [chart,eval_rename,H,E] using hd
    · intro a
      simpa only [chart,eval_rename,H,E] using hn a

/-- The sharp grouped pair detector on any finite collection of
actual disjoint groups of size >=2, possibly of different sizes
and using different fixed first-plane basis directions. -/
theorem exclusion [Fintype P] [Fintype R] [Fintype I] [Fintype J]
    (L : R → Type) [∀ r,Fintype (L r)]
    (A B : R → I → J → MvPolynomial P ℂ)
    (N p : R → ℕ)
    (hg : ∀ r,2 ≤ Fintype.card (L r))
    (hN : ∀ r,2*Fintype.card (L r)-1 ≤ N r)
    (hp : ∀ r,Fintype.card (L r)+1 ≤ p r)
    (hbudget : Fintype.card P < ∑ r,Fintype.card (L r)*(Fintype.card (L r)+1)) :
    ∃ H : MvPolynomial (Σ r,L r × (J ⊕ I)) ℂ,H ≠ 0 ∧
      ∀ (x : P → ℂ) (y : ∀ r,L r → J → ℂ) (z : ∀ r,L r → I → ℂ),
        (∀ r,N r ≤ Matrix.rank (fun i j => eval x (A r i j))) →
        (∀ r (mu : ℂ),p r ≤ Matrix.rank
          (fun i j => eval x (B r i j)-mu*eval x (A r i j))) →
        (∀ r,GroupChartCover.Incident (fun i j => eval x (A r i j))
          (fun i j => eval x (B r i j)) (y r) (z r)) →
        eval (fun a : Σ r,L r × (J ⊕ I) => actual (y a.1) (z a.1) a.2) H=0 := by
  classical
  let W (r : R) := GroupChartCover.Pattern (L r) I J (N r) (p r)
  let Q (r : R) := L r × (J ⊕ I)
  let F (r : R) (w : W r) := Free w
  let : ∀ r,Finite (W r) := fun r => by
    dsimp only [W,GroupChartCover.Pattern]
    infer_instance
  let : ∀ r (w : W r),Fintype (F r w) := fun _ w => freeFintype w
  obtain ⟨H,hH,hzero⟩ := SharedChartExclusion.exclusion
    (W:=W) (Q:=Q) (Free:=F) (fun r w => chart (A r) (B r) w)
    (fun r => Fintype.card (L r)*(Fintype.card (L r)+1)) hbudget
  refine ⟨H,hH,?_⟩
  intro x y z ha hb hi
  apply hzero x (fun r => actual (y r) (z r))
  intro r
  exact covers (A r) (B r) x (y r) (z r) (hg r) (hN r) (hp r)
    (ha r) (hb r) (hi r)


end ResearchVerification.Friedland.SquareH2.SharedPairGroups

end

-- ResearchVerification.Friedland.SquareH2.PairGroupedDetector
section



/-! The sharp grouped pair detector on a fixed actual linear
coefficient family. Projectivize a nonzero coefficient at q and
use the same projective parameters for every disjoint outgoing
group. The common scale preserves the genuine pencil ranks and
the coupled equations. No independent quotient entries are used.

In particular dim <= sum_g g(g+1) is sufficient, not a strict
dimension bound on the original linear space. The needed strict
bound is obtained by removing one projective coordinate. -/

namespace ResearchVerification.Friedland.SquareH2.PairGroupedDetector

open MvPolynomial Matrix
open ProjectiveLinearRadial
open scoped BigOperators

variable {K I J R : Type}

noncomputable def contractPoly {P : Type}
    (F : MultiRadialPairCharts.Family P J I 2) (a : Fin 2 → ℂ)
    (i : I) (j : J) : MvPolynomial P ℂ :=
  ∑ l,MvPolynomial.C (a l)*F l j i

theorem eval_contract {P : Type}
    (F : MultiRadialPairCharts.Family P J I 2) (a : Fin 2 → ℂ)
    (x : P → ℂ) :
    (fun i j => eval x (contractPoly F a i j))=
      MultiRadialSelection.combination (MultiRadialPairCharts.evalFamily F x) a := by
  funext i j
  simp only [contractPoly,map_sum,map_mul,eval_C,
    MultiRadialSelection.combination,MultiRadialPairCharts.evalFamily]

/-- Multiplying the whole coefficient family by one nonzero scalar
multiplies every contraction by that scalar. -/
theorem combination_scale (F : Fin 2 → J → I → ℂ)
    (a : Fin 2 → ℂ) (c : ℂ) :
    MultiRadialSelection.combination (fun l j i => c*F l j i) a=
      c • MultiRadialSelection.combination F a := by
  ext i j
  change (∑ l,a l*(c*F l j i))=c*(∑ l,a l*F l j i)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem pencil_eq (F : Fin 2 → J → I → ℂ)
    (a b : Fin 2 → ℂ) (mu : ℂ) :
    MultiRadialSelection.combination F b -
        mu • MultiRadialSelection.combination F a=
      MultiRadialSelection.combination F (fun l => b l-mu*a l) := by
  ext i j
  change (∑ l,b l*F l j i)-mu*(∑ l,a l*F l j i)=
    ∑ l,(b l-mu*a l)*F l j i
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem incident_scale {L : Type} [Fintype I] [Fintype J]
    (A B : Matrix I J ℂ) (y : L → J → ℂ) (z : L → I → ℂ)
    (c : ℂ) (h : GroupChartCover.Incident A B y z) :
    GroupChartCover.Incident (c • A) (c • B) y z := by
  constructor
  · intro i j
    rw [Matrix.smul_mulVec,smul_dotProduct,h.1 i j,smul_zero]
  · intro i
    rw [Matrix.smul_mulVec,smul_dotProduct,h.2 i,smul_zero]

/-- The projective chart specializes to the actual contracted
matrix, scaled by the single chosen coefficient. -/
theorem projective_contract [Fintype K]
    (B : Coeff K J I 2) (f : K → ℂ) (q : K) (hq : f q ≠ 0)
    (a : Fin 2 → ℂ) :
    (fun i j => eval (fun t : Param q => f t.val/f q)
      (contractPoly (chart B q) a i j))=
      (f q)⁻¹ • MultiRadialSelection.combination (value B f) a := by
  rw [eval_contract,chart_eval B f q hq,combination_scale]

/-- A nonempty open of outgoing long factors kills all coefficient
vectors in the actual fixed linear family having the stated
contraction rank bounds and obeying the coupled equations.
The two directions of every group are fixed before the
coefficients are chosen. -/
theorem grouped_open [Fintype K] [Fintype R] [Fintype I] [Fintype J]
    (L : R → Type) [∀ r,Fintype (L r)]
    (B : Coeff K J I 2) (a b : R → Fin 2 → ℂ)
    (hdir : ∀ r,a r ≠ 0)
    (hpencil : ∀ r (mu : ℂ),(fun l => b r l-mu*a r l) ≠ 0)
    (N p : R → ℕ)
    (hg : ∀ r,2 ≤ Fintype.card (L r))
    (hN : ∀ r,2*Fintype.card (L r)-1 ≤ N r)
    (hp : ∀ r,Fintype.card (L r)+1 ≤ p r)
    (hdim : Fintype.card K ≤ ∑ r,Fintype.card (L r)*(Fintype.card (L r)+1)) :
    ∃ H : MvPolynomial (Σ r,L r × (J ⊕ I)) ℂ,H ≠ 0 ∧
      ∀ (y : ∀ r,L r → J → ℂ) (z : ∀ r,L r → I → ℂ),
        eval (fun t : Σ r,L r × (J ⊕ I) =>
          GroupChartComposition.actual (y t.1) (z t.1) t.2) H ≠ 0 →
        ∀ f : K → ℂ,
          (∀ r (v : Fin 2 → ℂ),v ≠ 0 →
            N r ≤ (MultiRadialSelection.combination (value B f) v).rank ∧
            p r ≤ (MultiRadialSelection.combination (value B f) v).rank) →
          (∀ r,GroupChartCover.Incident
            (MultiRadialSelection.combination (value B f) (a r))
            (MultiRadialSelection.combination (value B f) (b r)) (y r) (z r)) →
          f=0 := by
  classical
  have hb (q : K) : Fintype.card (Param q) <
      ∑ r,Fintype.card (L r)*(Fintype.card (L r)+1) := by
    rw [param_card]
    have hpos : 0 < Fintype.card K := Fintype.card_pos_iff.mpr ⟨q⟩
    omega
  choose Q hQ hbad using fun q : K =>
    SharedPairGroups.exclusion L
      (fun r => contractPoly (chart B q) (a r))
      (fun r => contractPoly (chart B q) (b r))
      N p hg hN hp (hb q)
  refine ⟨∏ q,Q q,Finset.prod_ne_zero_iff.mpr (fun q _ => hQ q),?_⟩
  intro y z hgood f hmin hinc
  rw [map_prod] at hgood
  by_contra hf
  have hex : ∃ q,f q ≠ 0 := by
    by_contra! H
    exact hf (funext H)
  obtain ⟨q,hq⟩ := hex
  let x : Param q → ℂ := fun t => f t.val/f q
  let c : ℂ := (f q)⁻¹
  have hc : c ≠ 0 := inv_ne_zero hq
  have hA (r : R) :
      (fun i j => eval x (contractPoly (chart B q) (a r) i j))=
        c • MultiRadialSelection.combination (value B f) (a r) :=
    projective_contract B f q hq (a r)
  have hB (r : R) :
      (fun i j => eval x (contractPoly (chart B q) (b r) i j))=
        c • MultiRadialSelection.combination (value B f) (b r) :=
    projective_contract B f q hq (b r)
  have hrA (r : R) : N r ≤ Matrix.rank
      (fun i j => eval x (contractPoly (chart B q) (a r) i j)) := by
    rw [hA r,Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero hc)]
    exact (hmin r (a r) (hdir r)).1
  have hrB (r : R) (mu : ℂ) : p r ≤ Matrix.rank
      (fun i j => eval x (contractPoly (chart B q) (b r) i j)-
        mu*eval x (contractPoly (chart B q) (a r) i j)) := by
    change p r ≤ Matrix.rank
      (((fun i j => eval x (contractPoly (chart B q) (b r) i j)) : Matrix I J ℂ)-
        mu • ((fun i j => eval x (contractPoly (chart B q) (a r) i j)) : Matrix I J ℂ))
    rw [hA r,hB r]
    have he : c • MultiRadialSelection.combination (value B f) (b r)-
        mu • (c • MultiRadialSelection.combination (value B f) (a r))=
        c • (MultiRadialSelection.combination (value B f) (b r)-
          mu • MultiRadialSelection.combination (value B f) (a r)) := by
      rw [smul_sub,smul_smul,smul_smul,mul_comm mu c]
    change p r ≤ Matrix.rank
      (c • MultiRadialSelection.combination (value B f) (b r) -
        mu • (c • MultiRadialSelection.combination (value B f) (a r)))
    calc
      p r ≤ (MultiRadialSelection.combination (value B f)
          (fun l => b r l-mu*a r l)).rank := (hmin r _ (hpencil r mu)).2
      _ = (MultiRadialSelection.combination (value B f) (b r) -
          mu • MultiRadialSelection.combination (value B f) (a r)).rank :=
        congrArg Matrix.rank (pencil_eq (value B f) (a r) (b r) mu).symm
      _ = (c • (MultiRadialSelection.combination (value B f) (b r) -
          mu • MultiRadialSelection.combination (value B f) (a r))).rank :=
        (Matrix.rank_smul_of_mem_nonZeroDivisors _
          (mem_nonZeroDivisors_of_ne_zero hc)).symm
      _ = _ := congrArg Matrix.rank he.symm
  have hi (r : R) : GroupChartCover.Incident
      (fun i j => eval x (contractPoly (chart B q) (a r) i j))
      (fun i j => eval x (contractPoly (chart B q) (b r) i j)) (y r) (z r) := by
    rw [hA r,hB r]
    exact incident_scale _ _ _ _ c (hinc r)
  exact (Finset.prod_ne_zero_iff.mp hgood q (Finset.mem_univ q))
    (hbad q x y z hrA hrB hi)


end ResearchVerification.Friedland.SquareH2.PairGroupedDetector

end

-- ResearchVerification.Friedland.SquareH2.GroupedScheduleCapacity
section



/-! Interface between the original variable-slack grouped schedule
and the sharp projective pair detector. The outgoing label count is
B=sum g, the repeated-slope carry is S=sum g(g-1), and the actual
detector capacity is d B+S=sum g(g+d-1). All of these counts refer
to the same groups; no new labels are spent. -/

namespace ResearchVerification.Friedland.SquareH2.GroupedScheduleCapacity

open MvPolynomial
open scoped BigOperators

variable {R K I J : Type}

def outgoingCount [Fintype R] (g : R → ℕ) : ℕ :=
  ∑ r,g r

def carry [Fintype R] (g : R → ℕ) : ℕ :=
  ∑ r,g r*(g r-1)

theorem capacity_eq [Fintype R] (d : ℕ) (g : R → ℕ) :
    (∑ r,g r*(g r+d-1))=d*outgoingCount g+carry g := by
  classical
  unfold outgoingCount carry
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : g r=0
  · simp [h]
  · have H : g r+d-1=d+(g r-1) := by omega
    rw [H,Nat.mul_add,Nat.mul_comm (g r) d]

theorem pair_capacity [Fintype R] (g : R → ℕ) :
    (∑ r,g r*(g r+1))=2*outgoingCount g+carry g := by
  have H := capacity_eq 2 g
  have h (r : R) : g r+2-1=g r+1 := by omega
  simpa only [h] using H

theorem triple_capacity [Fintype R] (g : R → ℕ) :
    (∑ r,g r*(g r+2))=3*outgoingCount g+carry g := by
  have H := capacity_eq 3 g
  have h (r : R) : g r+3-1=g r+2 := by omega
  simpa only [h] using H

/-- The uniform intrinsic minrank threshold 2G-1 implies both
actual pencil hypotheses for all outgoing pair groups with
2 <= g <= G. -/
theorem pair_rank_threshold {G g H : ℕ}
    (hg : 2 ≤ g) (hG : g ≤ G) (hH : 2*G-1 ≤ H) :
    2*g-1 ≤ H ∧ g+1 ≤ H := by omega

/-- The sharp grouped detector is now stated using the exact
outgoing count B and incoming carry S of the existing schedule,
not a new independently chosen rank or point budget. -/
theorem pair_schedule_open [Fintype K] [Fintype R] [Fintype I] [Fintype J]
    (L : R → Type) [∀ r,Fintype (L r)]
    (T : ProjectiveLinearRadial.Coeff K J I 2)
    (a b : R → Fin 2 → ℂ)
    (hdir : ∀ r,a r ≠ 0)
    (hpencil : ∀ r (mu : ℂ),(fun l => b r l-mu*a r l) ≠ 0)
    (G B S : ℕ)
    (hg : ∀ r,2 ≤ Fintype.card (L r))
    (hG : ∀ r,Fintype.card (L r) ≤ G)
    (hB : outgoingCount (fun r => Fintype.card (L r))=B)
    (hS : carry (fun r => Fintype.card (L r))=S)
    (hdim : Fintype.card K ≤ 2*B+S) :
    ∃ H : MvPolynomial (Σ r,L r × (J ⊕ I)) ℂ,H ≠ 0 ∧
      ∀ (y : ∀ r,L r → J → ℂ) (z : ∀ r,L r → I → ℂ),
        eval (fun t : Σ r,L r × (J ⊕ I) =>
          GroupChartComposition.actual (y t.1) (z t.1) t.2) H ≠ 0 →
        ∀ f : K → ℂ,
          (∀ v : Fin 2 → ℂ,v ≠ 0 →
            2*G-1 ≤ (MultiRadialSelection.combination
              (ProjectiveLinearRadial.value T f) v).rank) →
          (∀ r,GroupChartCover.Incident
            (MultiRadialSelection.combination (ProjectiveLinearRadial.value T f) (a r))
            (MultiRadialSelection.combination (ProjectiveLinearRadial.value T f) (b r))
            (y r) (z r)) →
          f=0 := by
  have hc : Fintype.card K ≤
      ∑ r,Fintype.card (L r)*(Fintype.card (L r)+1) := by
    rw [pair_capacity (fun r => Fintype.card (L r)),hB,hS]
    exact hdim
  obtain ⟨H,hH,hgood⟩ := PairGroupedDetector.grouped_open L T a b hdir hpencil
    (fun r => 2*Fintype.card (L r)-1) (fun r => Fintype.card (L r)+1)
    hg (fun _ => le_rfl) (fun _ => le_rfl) hc
  refine ⟨H,hH,?_⟩
  intro y z hv f hmin hi
  apply hgood y z hv f _ hi
  intro r v hn
  exact pair_rank_threshold (hg r) (hG r) (hmin v hn)


end ResearchVerification.Friedland.SquareH2.GroupedScheduleCapacity

end

-- ResearchVerification.Friedland.SquareH2.PairKernelGroupAssembly
section



/-! The actual local normalized two-plane detector. First choose
the non-outgoing radial coordinates on the common corank and
minrank open. Then take a basis of their ACTUAL kernel, and apply
the grouped detector to that fixed linear coefficient family.
The outgoing long pairs are disjoint from the already chosen
external pairs, and are used only once.

This is the local geometric connection needed by the existing
even/odd grouped schedule. It deliberately does not assert the
global block/label embeddings or the all-axis schedule theorem. -/

namespace ResearchVerification.Friedland.SquareH2.PairKernelGroupAssembly

open Matrix MvPolynomial PairOwnConormal PairLocalMinrank PairExactCorank
open scoped BigOperators Classical

variable {I U E O : Type}
variable [Fintype I] [Fintype U] [Fintype E] [Fintype O]

noncomputable abbrev Ker (t : I → ℂ) (v : Points I U E → ℂ) :=
  LinearMap.ker (radialMap t v)

noncomputable def kerBasis (t : I → ℂ) (v : Points I U E → ℂ) :
    Module.Basis (Fin (Module.finrank ℂ (Ker t v))) ℂ (Ker t v) := by
  classical
  letI : Module.Free ℂ (Ker t v) := Module.Free.of_divisionRing ℂ (Ker t v)
  exact Module.finBasis ℂ (Ker t v)

noncomputable def kerCoeff (t : I → ℂ) (v : Points I U E → ℂ) :
    ProjectiveLinearRadial.Coeff (Fin (Module.finrank ℂ (Ker t v)))
      (Axis I U) (Axis I U) 2 :=
  fun k l i j => ((kerBasis t v k).val).val (l,i,j)

omit [Fintype E] in
theorem value_basis (t : I → ℂ) (v : Points I U E → ℂ) (F : Ker t v) :
    ProjectiveLinearRadial.value (kerCoeff t v) ((kerBasis t v).equivFun F)=
      fun l i j => F.val.val (l,i,j) := by
  classical
  let b := kerBasis t v
  have H := b.sum_equivFun F
  funext l i j
  have h := congrArg (fun X : Ker t v => X.val.val (l,i,j)) H
  simpa only [ProjectiveLinearRadial.value,kerCoeff,b,Submodule.coe_sum,
    Submodule.coe_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using h

omit [Fintype E] in
/-- Turn a given actual kernel dimension and intrinsic minrank
into one common nonzero outgoing-group polynomial. -/
theorem outgoing_open (t : I → ℂ) (v : Points I U E → ℂ)
    (L : O → Type) [∀ r,Fintype (L r)]
    (a b : O → Fin 2 → ℂ)
    (ha : ∀ r,a r ≠ 0)
    (hab : ∀ r (mu : ℂ),(fun l => b r l-mu*a r l) ≠ 0)
    (G B S : ℕ)
    (hg : ∀ r,2 ≤ Fintype.card (L r))
    (hG : ∀ r,Fintype.card (L r) ≤ G)
    (hB : GroupedScheduleCapacity.outgoingCount (fun r => Fintype.card (L r))=B)
    (hS : GroupedScheduleCapacity.carry (fun r => Fintype.card (L r))=S)
    (hdim : Module.finrank ℂ (Ker t v) ≤ 2*B+S)
    (hmin : ∀ F : Tensor I U,Conditions t F → Radial v F → F ≠ 0 →
      ∀ d : Fin 2 → ℂ,d ≠ 0 → 2*G-1 ≤ (contraction F d).rank) :
    ∃ Q : MvPolynomial (Σ r,L r × (Axis I U ⊕ Axis I U)) ℂ,Q ≠ 0 ∧
      ∀ (y z : ∀ r,L r → Axis I U → ℂ),
        eval (fun q : Σ r,L r × (Axis I U ⊕ Axis I U) =>
          GroupChartComposition.actual (y q.1) (z q.1) q.2) Q ≠ 0 →
        ∀ F : Tensor I U,Conditions t F → Radial v F →
          (∀ r,GroupChartCover.Incident
            (MultiRadialSelection.combination (fun l i j => F (l,i,j)) (a r))
            (MultiRadialSelection.combination (fun l i j => F (l,i,j)) (b r))
            (y r) (z r)) → F=0 := by
  classical
  let K := Fin (Module.finrank ℂ (Ker t v))
  have hcard : Fintype.card K ≤ 2*B+S := by
    simpa only [K,Fintype.card_fin] using hdim
  obtain ⟨Q,hQ,hgood⟩ := GroupedScheduleCapacity.pair_schedule_open
    L (kerCoeff t v) a b ha hab G B S hg hG hB hS hcard
  refine ⟨Q,hQ,?_⟩
  intro y z hv F hF hrad hinc
  by_contra hnon
  let F₀ : Ker t v := ⟨⟨F,hF⟩,(ker_iff t v ⟨F,hF⟩).mpr hrad⟩
  let f : K → ℂ := (kerBasis t v).equivFun F₀
  have he : ProjectiveLinearRadial.value (kerCoeff t v) f=
      fun l i j => F (l,i,j) := value_basis t v F₀
  have hrank (d : Fin 2 → ℂ) (hd : d ≠ 0) :
      2*G-1 ≤ (MultiRadialSelection.combination
        (ProjectiveLinearRadial.value (kerCoeff t v) f) d).rank := by
    rw [he,show MultiRadialSelection.combination (fun l i j => F (l,i,j)) d=
      (contraction F d).transpose from rfl,Matrix.rank_transpose]
    exact hmin F hF hrad hnon d hd
  have hi : ∀ r,GroupChartCover.Incident
      (MultiRadialSelection.combination (ProjectiveLinearRadial.value (kerCoeff t v) f) (a r))
      (MultiRadialSelection.combination (ProjectiveLinearRadial.value (kerCoeff t v) f) (b r))
      (y r) (z r) := by
    simpa only [he] using hinc
  have hz := hgood y z hv f hrank hi
  have hzero : (kerBasis t v).equivFun (0 : Ker t v)=0 :=
    (kerBasis t v).equivFun.map_zero
  have h₀ : F₀=0 := (kerBasis t v).equivFun.injective
    (hz.trans hzero.symm)
  exact hnon (congrArg (fun X : Ker t v => X.val.val) h₀)

/-- The exact corank and minrank opens coexist on the same
non-outgoing tuple. The outgoing tuple is then chosen for the
actual resulting kernel, not for an unrelated family. -/
theorem local_detector (t : I → ℂ) (Gin : ℕ)
    (L : O → Type) [∀ r,Fintype (L r)]
    (a b : O → Fin 2 → ℂ)
    (ha : ∀ r,a r ≠ 0)
    (hab : ∀ r (mu : ℂ),(fun l => b r l-mu*a r l) ≠ 0)
    (G B S : ℕ)
    (hg : ∀ r,2 ≤ Fintype.card (L r))
    (hG : ∀ r,Fintype.card (L r) ≤ G)
    (hB : GroupedScheduleCapacity.outgoingCount (fun r => Fintype.card (L r))=B)
    (hS : GroupedScheduleCapacity.carry (fun r => Fintype.card (L r))=S)
    (hm : 2 ≤ Fintype.card (Axis I U))
    (htotal : 2*Fintype.card (Axis I U)-1 ≤ Fintype.card I+Fintype.card E)
    (hin : ∀ g : Option I,Nat.card (PairSupportCardinality.Group t g) ≤ Gin)
    (hcarrier : (Fintype.card U+Gin)^2-Gin ≤ Fintype.card E)
    (hdeficit : 2*Fintype.card U*Fintype.card U+
      2*Fintype.card I*Fintype.card U+Nat.card (Same t)-2*Fintype.card E ≤ 2*B+S)
    (hgate : ∃ P : MvPolynomial (Points I U E) ℂ,P ≠ 0 ∧
      ∀ v : Points I U E → ℂ,eval v P ≠ 0 →
        ∀ F : Tensor I U,Conditions t F → Radial v F → F ≠ 0 →
          ∀ d : Fin 2 → ℂ,d ≠ 0 → 2*G-1 ≤ (contraction F d).rank) :
    ∃ (v : Points I U E → ℂ) (y z : ∀ r,L r → Axis I U → ℂ),
      ∀ F : Tensor I U,Conditions t F → Radial v F →
        (∀ r,GroupChartCover.Incident
          (MultiRadialSelection.combination (fun l i j => F (l,i,j)) (a r))
          (MultiRadialSelection.combination (fun l i j => F (l,i,j)) (b r))
          (y r) (z r)) → F=0 := by
  classical
  obtain ⟨A,hA,hcorank⟩ := corank_open_total (R:=E) t Gin hm
    (by simpa only [two_mul] using htotal) hin hcarrier
  obtain ⟨P,hP,hmin⟩ := hgate
  have hex : ∃ v : Points I U E → ℂ,eval v (A*P) ≠ 0 := by
    by_contra! hz
    apply mul_ne_zero hA hP
    apply MvPolynomial.funext
    intro v
    rw [hz v,map_zero]
  obtain ⟨v,hv⟩ := hex
  rw [map_mul] at hv
  have hd : Module.finrank ℂ (Ker t v) ≤ 2*B+S := by
    change Module.finrank ℂ (LinearMap.ker (radialMap t v)) ≤ _
    rw [hcorank v (left_ne_zero_of_mul hv)]
    exact hdeficit
  obtain ⟨Q,hQ,hgood⟩ := outgoing_open t v L a b ha hab G B S hg hG hB hS hd
    (hmin v (right_ne_zero_of_mul hv))
  have hex' : ∃ w : (Σ r,L r × (Axis I U ⊕ Axis I U)) → ℂ,eval w Q ≠ 0 := by
    by_contra! hz
    apply hQ
    apply MvPolynomial.funext
    intro w
    rw [hz w,map_zero]
  obtain ⟨w,hw⟩ := hex'
  let y (r : O) (l : L r) (i : Axis I U) := w ⟨r,l,.inl i⟩
  let z (r : O) (l : L r) (i : Axis I U) := w ⟨r,l,.inr i⟩
  have he : (fun q : Σ r,L r × (Axis I U ⊕ Axis I U) =>
      GroupChartComposition.actual (y q.1) (z q.1) q.2)=w := by
    funext q
    rcases q with ⟨r,l,i|i⟩ <;> rfl
  refine ⟨v,y,z,hgood y z (by rw [he]; exact hw)⟩

/-- The no-outgoing case is exact corank zero and needs no minrank
hypothesis beyond the total-budget corank gate. -/
theorem terminal_detector (t : I → ℂ) (Gin : ℕ)
    (hm : 2 ≤ Fintype.card (Axis I U))
    (htotal : 2*Fintype.card (Axis I U)-1 ≤ Fintype.card I+Fintype.card E)
    (hin : ∀ g : Option I,Nat.card (PairSupportCardinality.Group t g) ≤ Gin)
    (hcarrier : (Fintype.card U+Gin)^2-Gin ≤ Fintype.card E)
    (hzero : 2*Fintype.card U*Fintype.card U+
      2*Fintype.card I*Fintype.card U+Nat.card (Same t) ≤ 2*Fintype.card E) :
    ∃ v : Points I U E → ℂ,
      ∀ F : Tensor I U,Conditions t F → Radial v F → F=0 := by
  classical
  obtain ⟨Q,hQ,hcorank⟩ := corank_open_total (R:=E) t Gin hm
    (by simpa only [two_mul] using htotal) hin hcarrier
  have hex : ∃ v : Points I U E → ℂ,eval v Q ≠ 0 := by
    by_contra! hz
    apply hQ
    apply MvPolynomial.funext
    intro v
    rw [hz v,map_zero]
  obtain ⟨v,hv⟩ := hex
  have hdim : Module.finrank ℂ (Ker t v)=0 := by
    change Module.finrank ℂ (LinearMap.ker (radialMap t v))=0
    rw [hcorank v hv,Nat.sub_eq_zero_of_le hzero]
  have hK : Subsingleton (Ker t v) := Module.finrank_zero_iff.mp hdim
  refine ⟨v,?_⟩
  intro F hF hrad
  let X : Ker t v := ⟨⟨F,hF⟩,(ker_iff t v ⟨F,hF⟩).mpr hrad⟩
  let _ : Subsingleton (Ker t v) := hK
  exact congrArg (fun X : Ker t v => X.val.val) (Subsingleton.elim X 0)


end ResearchVerification.Friedland.SquareH2.PairKernelGroupAssembly

end

-- ResearchVerification.Friedland.SquareH2.PairScheduleLocal
section



/-! Exact local two-plane detector for the original variable-slack
group schedule, with the original critical point count. The
total ambient rank-one gate is automatic at a>=8. For outgoing
groups the higher minrank gate is the original disjunction of
ambient total-pair or structured external-pair bounds.

This closes the local pair source interface without relying on
a separate exceptional common-factor incidence theorem. Global
label embeddings, three-plane overmark, finite schedule coverage,
and official H2 still require their own checked proofs. -/

namespace ResearchVerification.Friedland.SquareH2.PairScheduleLocal

open Matrix MvPolynomial PairOwnConormal PairLocalMinrank
open scoped BigOperators Classical

/-- Exact natural-number form of the carry bound. In the proof
the quantity N-2E is truncated at zero, as in the actual kernel
dimension, rather than treated as a signed dimension. -/
theorem deficit_bound (a m B k S₀ S₁ : ℕ)
    (ha : 8 ≤ a) (hm : a ≤ m) (hB : B ≤ m) (hk : k ≤ m)
    (hcarry : 2*(m*m-SquareWidthAnchors.expected a m)+S₀ ≤ k*(2*m-2)+S₁) :
    2*(m-k)*(m-k)+2*k*(m-k)+S₀-
      2*(SquareWidthAnchors.expected a m-B-k) ≤ 2*B+S₁ := by
  let r := SquareWidthAnchors.expected a m
  let u := m-k
  let E := r-B-k
  have hr := PartialNormalizedAmbient.expected_ge_three a m ha hm
  have hrle := (SquareGroupedArithmetic.rounding_bounds a m (by omega) hm).1
  change r ≤ m*m at hrle
  change 3*m ≤ r at hr
  have he : E+B+k=r := by dsimp [E]; omega
  have hu : u+k=m := Nat.sub_add_cancel hk
  have hv : m*m-r+r=m*m := Nat.sub_add_cancel hrle
  have hL : 2*m-2+2=2*m := by omega
  have hkm : k*(2*m-2)+2*k=2*k*m := by
    calc
      _ = k*(2*m-2+2) := by ring
      _ = _ := by rw [hL]; ring
  have hN : 2*u*u+2*k*u+2*k*m=2*m*m := by
    calc
      _ = 2*(u+k)*(u+k) := by rw [← hu]; ring
      _ = _ := by rw [hu]
  have hV : 2*(m*m-r)+2*r=2*m*m := by
    rw [← Nat.mul_add,hv,Nat.mul_assoc]
  change 2*(m*m-r)+S₀ ≤ k*(2*m-2)+S₁ at hcarry
  change 2*u*u+2*k*u+S₀-2*E ≤ 2*B+S₁
  omega

variable {I U E : Type} [Fintype I] [Fintype U] [Fintype E]

/-- The original minrank disjunction, using exactly the same
external variables for both alternatives. The incoming sparse
gate also rules out zero contractions of nonzero tensors. -/
theorem minrank_of_gate (t : I → ℂ) (Gin H : ℕ)
    (hH : 0 < H) (hm : H ≤ Fintype.card (Axis I U))
    (hin : ∀ g : Option I,Nat.card (PairSupportCardinality.Group t g) ≤ Gin)
    (hcarrier : (Fintype.card U+Gin)^2-Gin ≤ Fintype.card E)
    (hgate : H*(2*Fintype.card (Axis I U)-H) ≤ Fintype.card I+Fintype.card E ∨
      ∀ c x y z : ℕ,c+x+y+z ≤ H → c ≤ Fintype.card I →
        (Gin=1 → c=0) →
        x ≤ Fintype.card I-c → x ≤ Fintype.card U →
        y ≤ Fintype.card I-c → y ≤ Fintype.card U →
        z ≤ Fintype.card U-x → z ≤ Fintype.card U-y →
        StructuredMinrankCover.cost (Fintype.card I) (Fintype.card U)
          Gin c x y z ≤ Fintype.card E) :
    ∃ P : MvPolynomial (Points I U E) ℂ,P ≠ 0 ∧
      ∀ v : Points I U E → ℂ,eval v P ≠ 0 →
        ∀ F : Tensor I U,Conditions t F → Radial v F → F ≠ 0 →
          ∀ d : Fin 2 → ℂ,d ≠ 0 → H < (contraction F d).rank := by
  rcases hgate with ha|hs
  · have hsparse (g : Option I) :
        Nat.card (PairRankOneExclusion.Support (U:=U) t g) ≤ Fintype.card E := by
      rw [PairSupportCardinality.support_card]
      exact ((PairSupportCardinality.support_size_monotone
        (Fintype.card U)) (hin g)).trans hcarrier
    obtain ⟨P,hP,hgood⟩ := PairPartialAmbient.scalar_open (R:=E) t H hH hm ha
    obtain ⟨Q,hQ,hsparse⟩ := rank_one_open (R:=E) t hsparse
    refine ⟨P*Q,mul_ne_zero hP hQ,?_⟩
    intro v hv F hF hrad hn d hd
    rw [map_mul] at hv
    by_contra! hbad
    exact hn (hsparse v (right_ne_zero_of_mul hv) F hF hrad d hd
      (hgood v (left_ne_zero_of_mul hv) F hF hrad d hbad))
  · have hAxis : Nonempty (Axis I U) :=
      Fintype.card_pos_iff.mp (by omega)
    exact PairStructuredMinrank.minrank_open (R:=E) t Gin H hin hAxis hcarrier hs

/-- The exact local grouped schedule on the literal normalized
long coordinates. In addition to its given own slopes, it
constructs all actual external and outgoing factor pairs. -/
theorem grouped_detector {O : Type} [Fintype O]
    (a m k Gin G B S₀ S₁ : ℕ)
    (ha : 8 ≤ a) (hm : a ≤ m) (hk : k ≤ m) (hBm : B ≤ m)
    (t : Fin k → ℂ)
    (L : O → Type) [∀ r,Fintype (L r)]
    (d e : O → Fin 2 → ℂ)
    (hd : ∀ r,d r ≠ 0)
    (hde : ∀ r (mu : ℂ),(fun l => e r l-mu*d r l) ≠ 0)
    (hg : ∀ r,2 ≤ Fintype.card (L r))
    (hG : ∀ r,Fintype.card (L r) ≤ G)
    (hB : GroupedScheduleCapacity.outgoingCount (fun r => Fintype.card (L r))=B)
    (hS : GroupedScheduleCapacity.carry (fun r => Fintype.card (L r))=S₁)
    (hin : ∀ g : Option (Fin k),Nat.card (PairSupportCardinality.Group t g) ≤ Gin)
    (hsame : Nat.card (Same t)=S₀)
    (hcarrier : (m-k+Gin)^2-Gin ≤ SquareWidthAnchors.expected a m-B-k)
    (hcarry : 2*(m*m-SquareWidthAnchors.expected a m)+S₀ ≤ k*(2*m-2)+S₁)
    (H : ℕ) (hH : 0 < H) (hHm : H ≤ m) (hneed : 2*G-1 ≤ H+1)
    (hgate : H*(2*m-H) ≤ SquareWidthAnchors.expected a m-B ∨
      ∀ c x y z : ℕ,c+x+y+z ≤ H → c ≤ k →
        (Gin=1 → c=0) →
        x ≤ k-c → x ≤ m-k →
        y ≤ k-c → y ≤ m-k →
        z ≤ m-k-x → z ≤ m-k-y →
        StructuredMinrankCover.cost k (m-k) Gin c x y z ≤
          SquareWidthAnchors.expected a m-B-k) :
    let E := SquareWidthAnchors.expected a m-B-k
    ∃ (v : Points (Fin k) (Fin (m-k)) (Fin E) → ℂ)
      (y z : ∀ r,L r → Axis (Fin k) (Fin (m-k)) → ℂ),
      ∀ F : Tensor (Fin k) (Fin (m-k)),Conditions t F → Radial v F →
        (∀ r,GroupChartCover.Incident
          (MultiRadialSelection.combination (fun l i j => F (l,i,j)) (d r))
          (MultiRadialSelection.combination (fun l i j => F (l,i,j)) (e r))
          (y r) (z r)) → F=0 := by
  classical
  dsimp only
  let E := SquareWidthAnchors.expected a m-B-k
  have hdim : Fintype.card (Axis (Fin k) (Fin (m-k)))=m := by
    simp only [Axis,Fintype.card_sum,Fintype.card_fin]
    omega
  have htotal := PartialNormalizedAmbient.total_pair_budget a m B k ha hm hBm hk
  have hcount : k+E=SquareWidthAnchors.expected a m-B := htotal.1
  have hbudget : 2*m-1 ≤ k+E := htotal.2
  have hd₀ := deficit_bound a m B k S₀ S₁ ha hm hBm hk hcarry
  have hG' : H ≤ Fintype.card (Axis (Fin k) (Fin (m-k))) := by
    rwa [hdim]
  have hgate' :
      H*(2*Fintype.card (Axis (Fin k) (Fin (m-k)))-H) ≤
        Fintype.card (Fin k)+Fintype.card (Fin E) ∨
      ∀ c x y z : ℕ,c+x+y+z ≤ H → c ≤ Fintype.card (Fin k) →
        (Gin=1 → c=0) →
        x ≤ Fintype.card (Fin k)-c → x ≤ Fintype.card (Fin (m-k)) →
        y ≤ Fintype.card (Fin k)-c → y ≤ Fintype.card (Fin (m-k)) →
        z ≤ Fintype.card (Fin (m-k))-x → z ≤ Fintype.card (Fin (m-k))-y →
        StructuredMinrankCover.cost (Fintype.card (Fin k))
          (Fintype.card (Fin (m-k))) Gin c x y z ≤ Fintype.card (Fin E) := by
    simpa only [hdim,Fintype.card_fin,hcount,E] using hgate
  obtain ⟨P,hP,hmin⟩ := minrank_of_gate (E:=Fin E) t Gin H hH hG' hin
    (by simpa only [Fintype.card_fin] using hcarrier) hgate'
  apply PairKernelGroupAssembly.local_detector t Gin L d e hd hde G B S₁
    hg hG hB hS
  · rw [hdim]
    omega
  · simpa only [hdim,Fintype.card_fin] using hbudget
  · exact hin
  · simpa only [Fintype.card_fin] using hcarrier
  · simpa only [Fintype.card_fin,hsame] using hd₀
  · refine ⟨P,hP,?_⟩
    intro v hv F hF hr hn d' hd'
    have hh := hmin v hv F hF hr hn d' hd'
    omega

/-- The final or other zero-carry pair block needs neither a
higher minrank gate nor any outgoing labels. -/
theorem terminal_of_schedule (a m k Gin S₀ : ℕ)
    (ha : 8 ≤ a) (hm : a ≤ m) (hk : k ≤ m)
    (t : Fin k → ℂ)
    (hin : ∀ g : Option (Fin k),Nat.card (PairSupportCardinality.Group t g) ≤ Gin)
    (hsame : Nat.card (Same t)=S₀)
    (hcarrier : (m-k+Gin)^2-Gin ≤ SquareWidthAnchors.expected a m-k)
    (hcarry : 2*(m*m-SquareWidthAnchors.expected a m)+S₀ ≤ k*(2*m-2)) :
    ∃ v : Points (Fin k) (Fin (m-k))
      (Fin (SquareWidthAnchors.expected a m-k)) → ℂ,
      ∀ F : Tensor (Fin k) (Fin (m-k)),Conditions t F → Radial v F → F=0 := by
  classical
  let E := SquareWidthAnchors.expected a m-k
  have hdim : Fintype.card (Axis (Fin k) (Fin (m-k)))=m := by
    simp only [Axis,Fintype.card_sum,Fintype.card_fin]
    omega
  have htotal := (PartialNormalizedAmbient.total_pair_budget a m 0 k ha hm
    (by omega) hk).2
  have htotal' : 2*m-1 ≤ k+E := by
    simpa only [Nat.sub_zero,E] using htotal
  have hd₀ := deficit_bound a m 0 k S₀ 0 ha hm (by omega) hk
    (by simpa only [add_zero] using hcarry)
  have hd : 2*(m-k)*(m-k)+2*k*(m-k)+S₀ ≤ 2*E := by
    simp only [Nat.sub_zero,mul_zero,add_zero] at hd₀
    omega
  apply PairKernelGroupAssembly.terminal_detector t Gin
  · rw [hdim]
    omega
  · simpa only [hdim,Fintype.card_fin] using htotal'
  · exact hin
  · simpa only [Fintype.card_fin] using hcarrier
  · simpa only [Fintype.card_fin,hsame] using hd


end ResearchVerification.Friedland.SquareH2.PairScheduleLocal

end

-- ResearchVerification.Friedland.SquareH2.EvenScheduleRealization
section




/-! Direct even-square submission interface. The only hypotheses
beyond the original dimension constraints are the explicit group
schedule counts and scalar gate inequalities. Construct actual
point labels, receiver slopes, sender scales and coordinate maps,
then apply the literal local witness realization and common
global assembly. No unspecified local rank premise remains.

The existence of the group schedule in all admissible formats
is NOT proved by this module. -/

namespace ResearchVerification.Friedland.SquareH2.EvenScheduleRealization

open MvPolynomial Matrix PairOwnConormal
open ScheduleLabelRealization GroupedPolynomialAssembly
open scoped BigOperators Classical

variable {G : Type} [Fintype G] {s : ℕ}

def block (i : Fin (2*s)) : ℕ := i.val/2

def first (b : Fin s) : Fin 2 ≃ {i : Fin (2*s) // block i=b.val} where
  toFun l := ⟨⟨2*b.val+l.val,by have hb := b.isLt; have hl := l.isLt; omega⟩,
    by change (2*b.val+l.val)/2=b.val; have hl := l.isLt; omega⟩
  invFun i := ⟨i.val.val%2,Nat.mod_lt _ (by decide)⟩
  left_inv := by
    intro i
    apply Fin.ext
    change (2*b.val+i.val)%2=i.val
    have h := i.isLt
    omega
  right_inv := by
    intro i
    apply Subtype.ext
    apply Fin.ext
    have h := i.property
    unfold block at h
    change 2*b.val+i.val.val%2=i.val.val
    omega

noncomputable def k (b g : G → ℕ) (i : ℕ) : ℕ := Nat.card (Own b g i)
noncomputable def B (b g : G → ℕ) (i : ℕ) : ℕ := Nat.card (Out b g i)
noncomputable def Sin (b g : G → ℕ) (i : ℕ) : ℕ :=
  ∑ j : OwnGroup b i,g j.val*(g j.val-1)
noncomputable def Sout (b g : G → ℕ) (i : ℕ) : ℕ :=
  ∑ j : OutGroup b g i,g j.val*(g j.val-1)

/-- Arithmetic data for the fixed actual grouping. All cardinalities
in these hypotheses refer to the same group identifiers. -/
structure Gate (b g : G → ℕ) (a m i : ℕ) : Prop where
  own_le : k b g i ≤ m
  out_le : B b g i ≤ m
  witness : ∃ Gin Gout H : ℕ,
    (∀ j : OwnGroup b i,g j.val ≤ Gin) ∧
    (∀ j : OutGroup b g i,g j.val ≤ Gout) ∧
    (m-k b g i+Gin)^2-Gin ≤ SquareWidthAnchors.expected a m-B b g i-k b g i ∧
    2*(m*m-SquareWidthAnchors.expected a m)+Sin b g i ≤
      k b g i*(2*m-2)+Sout b g i ∧
    0 < H ∧ H ≤ m ∧ 2*Gout-1 ≤ H+1 ∧
    (H*(2*m-H) ≤ SquareWidthAnchors.expected a m-B b g i ∨
      ∀ c x y z : ℕ,c+x+y+z ≤ H → c ≤ k b g i →
        (Gin=1 → c=0) →
        x ≤ k b g i-c → x ≤ m-k b g i →
        y ≤ k b g i-c → y ≤ m-k b g i →
        z ≤ m-k b g i-x → z ≤ m-k b g i-y →
        StructuredMinrankCover.cost (k b g i) (m-k b g i) Gin c x y z ≤
          SquareWidthAnchors.expected a m-B b g i-k b g i)

set_option maxHeartbeats 2500000 in
/-- The local two-plane construction is independent of the parity of
the full first dimension. Only the actual two-element fiber matters.
This is the former even local proof with its fiber equivalence explicit. -/
theorem pair_local_witness (b g : G → ℕ) (a m i : ℕ)
    (block' : Fin a → ℕ) (first' : Fin 2 ≃ {j : Fin a // block' j=i})
    (ha : 8 ≤ a) (hm : a ≤ m)
    (hr : Nat.card (Points g)=SquareWidthAnchors.expected a m)
    (hg : Gate b g a m i) :
    ∃ v : P (Fin a) (Fin m) (Fin m) (Points g) G → ℂ,
      Function.Surjective ((localMatrix (J:=Fin m) (C:=Fin m)
        block' (owner b g) Sigma.fst (code (Points g)) i).map (eval v)).mulVec := by
  classical
  let n := k b g i
  let q := B b g i
  let e := SquareWidthAnchors.expected a m-q-n
  let OwnT := Own b g i
  let ExtT := Rest b g i
  let O := OutGroup b g i
  let L (j : O) := Fin (g j.val)
  have hk : Fintype.card OwnT=n := Nat.card_eq_fintype_card.symm
  have hq : Fintype.card (Σ j : O,L j)=q := Nat.card_eq_fintype_card.symm
  have he : Fintype.card ExtT=e := by
    rw [← Nat.card_eq_fintype_card]
    have h := Nat.card_congr (partition b g i)
    rw [Nat.card_sum,Nat.card_sum,hr] at h
    change n+(Nat.card ExtT+q)=SquareWidthAnchors.expected a m at h
    dsimp [e]
    omega
  let ek : Fin n ≃ OwnT := Fintype.equivOfCardEq (by rw [Fintype.card_fin,hk])
  let ee : Fin e ≃ ExtT := Fintype.equivOfCardEq (by rw [Fintype.card_fin,he])
  let label : PairLocalRealization.Labels (Fin n) (Fin e) L ≃ Points g :=
    (ek.sumCongr (ee.sumCongr (Equiv.refl (Σ j : O,L j)))).trans
      (partition b g i)
  let axis : Axis (Fin n) (Fin (m-n)) ≃ Fin m :=
    Fintype.equivOfCardEq (by
      simp only [Axis,Fintype.card_sum,Fintype.card_fin]
      have H := hg.own_le
      change n ≤ m at H
      omega)
  let t0 : OwnT → ℂ := slopes (fun j : OwnGroup b i => g j.val)
  let t : Fin n → ℂ := t0 ∘ ek
  obtain ⟨Gin,Gout,H,hin,hout,hcarrier,hcarry,hH,hHm,hneed,hgate⟩ := hg.witness
  have hfib (j : Option (Fin n)) : Nat.card (PairSupportCardinality.Group t j) ≤ Gin := by
    rw [Nat.card_congr (groupReindex ek t0 j)]
    exact fiber_bound _ Gin hin (j.map ek)
  have hsame : Nat.card (Same t)=Sin b g i := by
    rw [Nat.card_congr (sameReindex ek t0)]
    exact same_card _
  have hB : GroupedScheduleCapacity.outgoingCount (fun j : O => Fintype.card (L j))=q := by
    rw [← hq,Fintype.card_sigma]
    rfl
  have hS : GroupedScheduleCapacity.carry (fun j : O => Fintype.card (L j))=
      Sout b g i := by
    simp only [GroupedScheduleCapacity.carry,L,Fintype.card_fin,Sout,O]
  have hdet := PairScheduleLocal.grouped_detector (O:=O) a m n Gin Gout q
    (Sin b g i) (Sout b g i) ha hm hg.own_le hg.out_le t L
    (fun _ => PairLocalRealization.dir 0) (fun _ => PairLocalRealization.dir 1)
    (fun _ => PairLocalRealization.dir_zero_nonzero)
    (fun _ mu => PairLocalRealization.dir_pencil mu)
    (fun j => by simpa only [L,Fintype.card_fin] using j.property.2)
    (fun j => by simpa only [L,Fintype.card_fin] using hout j)
    hB hS hfib hsame hcarrier hcarry H hH hHm hneed hgate
  apply PairLocalRealization.realize block' (owner b g) Sigma.fst (code (Points g))
    i first' axis label t
  · intro j
    exact own_owner b g i (ek j)
  · intro j l
    exact out_owner b g i ⟨j,l⟩
  · intro j l l'
    rfl
  · exact code_injective _
  · intro j j' h
    apply (slope_eq _ _ _).mpr
    apply Subtype.ext
    exact h
  · exact hdet

/-- The original even endpoint is preserved. -/
theorem local_witness (b g : G → ℕ) (m : ℕ)
    (ha : 8 ≤ 2*s) (hm : 2*s ≤ m)
    (hr : Nat.card (Points g)=SquareWidthAnchors.expected (2*s) m)
    (i : Fin s) (hg : Gate b g (2*s) m i.val) :
    ∃ v : P (Fin (2*s)) (Fin m) (Fin m) (Points g) G → ℂ,
      Function.Surjective ((localMatrix (J:=Fin m) (C:=Fin m)
        block (owner b g) Sigma.fst (code (Points g)) i.val).map (eval v)).mulVec :=
  pair_local_witness b g (2*s) m i.val block (first i) ha hm hr hg

/-- All-even geometric closure: a single actual group schedule
satisfying the literal arithmetic conditions proves the original
bounded integer factors, chosen before the arbitrary target tensor. -/
theorem bounded_of_schedule (b g : G → ℕ) (m : ℕ)
    (ha : 8 ≤ 2*s) (hm : 2*s ≤ m)
    (hr : Nat.card (Points g)=SquareWidthAnchors.expected (2*s) m)
    (hgate : ∀ i : Fin s,Gate b g (2*s) m i.val) :
    SquareWidthAnchors.BoundedSquare (2*s) m := by
  classical
  have hb (i : Fin (2*s)) : block i<s := by
    unfold block
    have hi := i.isLt
    omega
  have H := GroupedPolynomialAssembly.assemble s block (owner b g) Sigma.fst
    (code (Points g)) hb (fun i => local_witness b g m ha hm hr i (hgate i))
  let er : Fin (SquareWidthAnchors.expected (2*s) m) ≃ Points g :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,← Nat.card_eq_fintype_card,hr])
  apply GenericSquareGrowth.bounded_of_spans
  exact GenericSquareGrowth.reindex (Equiv.refl _) (Equiv.refl _) er H


end ResearchVerification.Friedland.SquareH2.EvenScheduleRealization

end

-- ResearchVerification.Friedland.SquareH2.EvenCountSchedule
section



/-! Compact literal group counts for the finite even regions of the
existing square proof. A row stores how many groups of each size
1,...,6 occur in a block. Actual labels are dependent finite indices.
Every arithmetic test is a decidable bounded natural proposition;
the soundness theorem uses the original local detector, not a
numerical rank oracle. -/

namespace ResearchVerification.Friedland.SquareH2.EvenCountSchedule

open ScheduleLabelRealization EvenScheduleRealization SquareWidthAnchors
open scoped BigOperators Nat

variable {s : ℕ}

abbrev Counts (s : ℕ) := Fin s → Fin 6 → ℕ
abbrev Large := {j : Fin 6 // 2 ≤ j.val+1}
abbrev Block (C : Counts s) (i : Fin s) := Σ j : Fin 6,Fin (C i j)
abbrev Groups (C : Counts s) := Σ i : Fin s,Block C i

def owner (C : Counts s) (j : Groups C) : ℕ := j.1.val
def size (C : Counts s) (j : Groups C) : ℕ := j.2.1.val+1

def marks (C : Counts s) (i : Fin s) : ℕ :=
  ∑ j : Fin 6,(j.val+1)*C i j

def incoming (C : Counts s) (i : Fin s) : ℕ :=
  ∑ j : Fin 6,(j.val+1)*j.val*C i j

def nextSize (C : Counts s) (i : Fin s) : ℕ :=
  if h : i.val+1 < s then
    ∑ j : Large,(j.val.val+1)*C ⟨i.val+1,h⟩ j.val
  else 0

def nextCarry (C : Counts s) (i : Fin s) : ℕ :=
  if h : i.val+1 < s then
    ∑ j : Large,(j.val.val+1)*j.val.val*C ⟨i.val+1,h⟩ j.val
  else 0

noncomputable def ownEquiv (C : Counts s) (i : Fin s) :
    Block C i ≃ OwnGroup (owner C) i.val :=
  Equiv.ofBijective (fun t => ⟨⟨i,t⟩,rfl⟩) (by
    constructor
    · intro x y h
      exact (Sigma.mk.inj_iff.mp (congrArg Subtype.val h)).2.eq
    · rintro ⟨⟨j,t⟩,hj⟩
      have he : j=i := Fin.ext hj
      subst j
      exact ⟨t,rfl⟩)

noncomputable def outEquiv (C : Counts s) (i : Fin s) (h : i.val+1 < s) :
    (Σ j : Large,Fin (C ⟨i.val+1,h⟩ j.val)) ≃
      OutGroup (owner C) (size C) i.val :=
  Equiv.ofBijective
    (fun t => ⟨⟨⟨i.val+1,h⟩,⟨t.1.val,t.2⟩⟩,rfl,t.1.property⟩) (by
    constructor
    · rintro ⟨j,x⟩ ⟨l,y⟩ H
      have H₀ := (Sigma.mk.inj_iff.mp (congrArg Subtype.val H)).2.eq
      have hj : j.val=l.val := congrArg Sigma.fst H₀
      have he : j=l := Subtype.ext hj
      subst l
      have H₁ : x=y := (Sigma.mk.inj_iff.mp H₀).2.eq
      subst y
      rfl
    · rintro ⟨⟨j,⟨l,t⟩⟩,hj,hl⟩
      have he : j=(⟨i.val+1,h⟩ : Fin s) := Fin.ext hj
      subst j
      exact ⟨⟨⟨l,hl⟩,t⟩,rfl⟩)

theorem own_counts (C : Counts s) (i : Fin s) :
    k (owner C) (size C) i.val=marks C i ∧
      Sin (owner C) (size C) i.val=incoming C i := by
  classical
  let e := ownEquiv C i
  constructor
  · unfold k
    rw [Nat.card_sigma]
    simp only [Nat.card_fin]
    rw [← e.sum_comp (fun t => size C t.val)]
    calc
      _ = ∑ t : Block C i, (t.1.val + 1) := by
        apply Finset.sum_congr rfl
        intro t _
        rfl
      _ = _ := by
        rw [Fintype.sum_sigma]
        simp [marks, Nat.mul_comm]
  · unfold Sin
    rw [← e.sum_comp (fun t => size C t.val*(size C t.val-1))]
    change (∑ t : Block C i,(t.1.val+1)*(t.1.val+1-1))=_
    rw [Fintype.sum_sigma]
    simp [incoming,mul_comm]

theorem out_counts (C : Counts s) (i : Fin s) :
    B (owner C) (size C) i.val=nextSize C i ∧
      Sout (owner C) (size C) i.val=nextCarry C i := by
  classical
  by_cases hi : i.val+1 < s
  · let e := outEquiv C i hi
    constructor
    · unfold B
      rw [Nat.card_sigma]
      simp only [Nat.card_fin]
      rw [← e.sum_comp (fun t => size C t.val)]
      calc
        _ = ∑ t : (Σ j : Large, Fin (C ⟨i.val+1,hi⟩ j.val)), (t.1.val.val + 1) := by
          apply Finset.sum_congr rfl
          intro t _
          rfl
        _ = _ := by
          rw [Fintype.sum_sigma]
          simp only [nextSize, dif_pos hi, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          apply Finset.sum_congr rfl
          intro j _
          exact Nat.mul_comm _ _
    · unfold Sout
      rw [← e.sum_comp (fun t => size C t.val*(size C t.val-1))]
      change (∑ t : (Σ j : Large,Fin (C ⟨i.val+1,hi⟩ j.val)),
        (t.1.val.val+1)*(t.1.val.val+1-1))=_
      rw [Fintype.sum_sigma]
      simp only [nextCarry, dif_pos hi, Nat.add_sub_cancel, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      apply Finset.sum_congr rfl
      intro j _
      exact Nat.mul_comm _ _
  · let : IsEmpty (OutGroup (owner C) (size C) i.val) :=
      ⟨fun j => by
        have hj := j.val.1.isLt
        have H : j.val.1.val=i.val+1 := j.property.1
        omega⟩
    constructor
    · unfold B
      rw [Nat.card_sigma]
      simp [nextSize,hi]
    · simp [Sout,nextCarry,hi]

theorem total_count (C : Counts s) :
    Nat.card (Points (size C))=∑ i,marks C i := by
  classical
  rw [Nat.card_sigma]
  simp only [Nat.card_fin]
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = ∑ t : Block C i, (t.1.val + 1) := by
      apply Finset.sum_congr rfl
      intro t _
      rfl
    _ = _ := by
      rw [Fintype.sum_sigma]
      simp [marks, Nat.mul_comm]

def inBound (C : Counts s) (i : Fin s) (G : ℕ) : Prop :=
  ∀ j : Fin 6,0 < C i j → j.val+1 ≤ G

def outBound (C : Counts s) (i : Fin s) (G : ℕ) : Prop :=
  if h : i.val+1 < s then ∀ j : Large,0 < C ⟨i.val+1,h⟩ j.val → j.val.val+1 ≤ G
  else True

theorem own_bound (C : Counts s) (i : Fin s) (G : ℕ) (h : inBound C i G)
    (j : OwnGroup (owner C) i.val) : size C j.val ≤ G := by
  rcases j with ⟨⟨b,⟨l,t⟩⟩,hb⟩
  have he : b=i := Fin.ext hb
  subst b
  exact h l (Nat.zero_lt_of_lt t.isLt)

theorem out_bound (C : Counts s) (i : Fin s) (G : ℕ) (h : outBound C i G)
    (j : OutGroup (owner C) (size C) i.val) : size C j.val ≤ G := by
  rcases j with ⟨⟨b,⟨l,t⟩⟩,hb,hl⟩
  have hi : i.val+1 < s := by have H := b.isLt; change b.val=i.val+1 at hb; omega
  have he : b=(⟨i.val+1,hi⟩ : Fin s) := Fin.ext hb
  subst b
  unfold outBound at h
  rw [dif_pos hi] at h
  exact h ⟨l,hl⟩ (Nat.zero_lt_of_lt t.isLt)

/-- Finite structured-rank chart test. Fin (H+1) ranges exactly over
all possible ranks; proof soundness below removes the finite indices. -/
def exactCost (k u G H E : ℕ) : Prop :=
  ∀ c x y z : Fin (H+1),c.val+x.val+y.val+z.val ≤ H → c.val ≤ k →
    (G=1 → c.val=0) →
    x.val ≤ k-c.val → x.val ≤ u → y.val ≤ k-c.val → y.val ≤ u →
    z.val ≤ u-x.val → z.val ≤ u-y.val →
    StructuredMinrankCover.cost k u G c.val x.val y.val z.val ≤ E

def closedCost (k u G H E : ℕ) : Prop :=
  1 ≤ G ∧ H ≤ k ∧ H ≤ 2*u ∧ 2*G-1 ≤ k-H ∧
    (H:ℤ)*((k:ℤ)+2*u)-(3*(H:ℤ)^2+3)/4 ≤ E

def numeric (C : Counts s) (m : ℕ) (i : Fin s) (Gin Gout H : ℕ) : Prop :=
  let n := marks C i
  let q := nextSize C i
  let r := expected (2*s) m
  let u := m-n
  let E := r-q-n
  n ≤ m ∧ q ≤ m ∧ inBound C i Gin ∧ outBound C i Gout ∧
    (u+Gin)^2-Gin ≤ E ∧
    2*(m*m-r)+incoming C i ≤ n*(2*m-2)+nextCarry C i ∧
    0 < H ∧ H ≤ m ∧ 2*Gout-1 ≤ H+1 ∧
    (H*(2*m-H) ≤ r-q ∨ closedCost n u Gin H E ∨ exactCost n u Gin H E)

instance (k u G H E : ℕ) : Decidable (exactCost k u G H E) := by
  unfold exactCost
  infer_instance

instance (k u G H E : ℕ) : Decidable (closedCost k u G H E) := by
  unfold closedCost
  infer_instance

instance (C : Counts s) (i : Fin s) (G : ℕ) : Decidable (inBound C i G) := by
  unfold inBound
  infer_instance

instance (C : Counts s) (i : Fin s) (G : ℕ) : Decidable (outBound C i G) := by
  unfold outBound
  split <;> infer_instance

instance (C : Counts s) (m : ℕ) (i : Fin s) (Gin Gout H : ℕ) :
    Decidable (numeric C m i Gin Gout H) := by
  unfold numeric
  infer_instance

theorem actual_gate (C : Counts s) (m : ℕ) (i : Fin s) (Gin Gout H : ℕ)
    (h : numeric C m i Gin Gout H) :
    Gate (owner C) (size C) (2*s) m i.val := by
  obtain ⟨hk,hs⟩ := own_counts C i
  obtain ⟨hb,ht⟩ := out_counts C i
  obtain ⟨hn,hq,hgin,hgout,hcarrier,hcarry,hpos,hmax,hneed,hg⟩ := h
  refine ⟨by rw [hk]; exact hn,by rw [hb]; exact hq,?_⟩
  refine ⟨Gin,Gout,H,own_bound C i Gin hgin,out_bound C i Gout hgout,?_,?_,hpos,hmax,hneed,?_⟩
  · rw [hk,hb]
    exact hcarrier
  · rw [hk,hs,ht]
    exact hcarry
  · rw [hk,hb]
    rcases hg with ha|hclosed|hexact
    · exact Or.inl ha
    · right
      intro c x y z hr hc _ hx hxu hy hyu hzx hzy
      obtain ⟨hG,hHk,hHu,hgap,hE⟩ := hclosed
      have HH := StructuredClosedBudget.cost_closed _ _ Gin H c x y z
        hG hHk hHu hgap hr hc hx hxu hy hyu hzx hzy
      exact_mod_cast HH.trans hE
    · right
      intro c x y z hr hc h0 hx hxu hy hyu hzx hzy
      exact hexact ⟨c,by omega⟩ ⟨x,by omega⟩ ⟨y,by omega⟩ ⟨z,by omega⟩
        hr hc h0 hx hxu hy hyu hzx hzy

/-- A compact arithmetic certificate proves the exact original
bounded-square statement by the actual group-label construction. -/
theorem bounded_of_numeric (C : Counts s) (m : ℕ)
    (Gin Gout H : Fin s → ℕ) (ha : 8 ≤ 2*s) (hm : 2*s ≤ m)
    (hr : (∑ i,marks C i)=expected (2*s) m)
    (hg : ∀ i,numeric C m i (Gin i) (Gout i) (H i)) :
    BoundedSquare (2*s) m := by
  apply bounded_of_schedule (owner C) (size C) m ha hm
  · rw [total_count]
    exact hr
  · intro i
    exact actual_gate C m i (Gin i) (Gout i) (H i) (hg i)

def entry (rows : Array (Array ℕ)) (i j : ℕ) : ℕ :=
  (rows[i]?.getD #[])[j]?.getD 0

def counts (s : ℕ) (rows : Array (Array ℕ)) : Counts s :=
  fun i j => entry rows i.val j.val

def parameter (s j : ℕ) (rows : Array (Array ℕ)) : Fin s → ℕ :=
  fun i => entry rows i.val j

/-- Columns 0..5 are group multiplicities; 6,7,8 are Gin,Gout,H. -/
theorem bounded_of_rows (s m : ℕ) (rows : Array (Array ℕ))
    (ha : 8 ≤ 2*s) (hm : 2*s ≤ m)
    (hr : (∑ i,marks (counts s rows) i)=expected (2*s) m)
    (hg : ∀ i,numeric (counts s rows) m i
      (parameter s 6 rows i) (parameter s 7 rows i) (parameter s 8 rows i)) :
    BoundedSquare (2*s) m :=
  bounded_of_numeric (counts s rows) m (parameter s 6 rows)
    (parameter s 7 rows) (parameter s 8 rows) ha hm hr hg


end ResearchVerification.Friedland.SquareH2.EvenCountSchedule

end

-- ResearchVerification.Friedland.SquareH2.SimplifiedSubmissionExactCostBridge
section



/-! Adapter to the existing exact finite schedule gate. The first import
is staged from submission-kernel/ClosedSchurCore.lean in the isolated
verification checkout, not an already accepted permanent module.
Source candidate; requires strict checking after the core passes. -/
namespace ResearchVerification.Friedland.SquareH2.ExactCostBridge

open EvenCountSchedule ClosedSchurCore

/-- The previous enumerated condition is now a two-value integer test.
The factor four and +3 preserve the exact floor, including odd H. -/
def endpointTest (k u G H E : ℕ) : Prop :=
  if G=1 then fourAt k u G H 0 ≤ 4*(E:ℤ)+3
  else max (fourAt k u G H (max 0 ((H:ℤ)-2*u)))
    (fourAt k u G H (min (k:ℤ) H)) ≤ 4*(E:ℤ)+3

instance (k u G H E : ℕ) : Decidable (endpointTest k u G H E) := by
  unfold endpointTest
  infer_instance

theorem exactCost_of_endpointTest (k u G H E : ℕ)
    (hG : 1 ≤ G) (hH : H ≤ k+u)
    (h : endpointTest k u G H E) : exactCost k u G H E := by
  intro c x y z hr hc hzero hx hxu hy hyu hzx hzy
  have hG' : (1:ℤ) ≤ G := by exact_mod_cast hG
  have hH' : (H:ℤ) ≤ (k:ℤ)+u := by exact_mod_cast hH
  have hc' : (c.val:ℤ) ≤ k := by exact_mod_cast hc
  have hsum : (c.val:ℤ)+x.val+y.val+z.val ≤ H := by exact_mod_cast hr
  have hx' : x.val+c.val ≤ k := by omega
  have hy' : y.val+c.val ≤ k := by omega
  have hxz' : x.val+z.val ≤ u := by omega
  have hyz' : y.val+z.val ≤ u := by omega
  have hx'' : (x.val:ℤ)+(c.val:ℤ) ≤ k := by exact_mod_cast hx'
  have hy'' : (y.val:ℤ)+(c.val:ℤ) ≤ k := by exact_mod_cast hy'
  have hxz'' : (x.val:ℤ)+(z.val:ℤ) ≤ u := by exact_mod_cast hxz'
  have hyz'' : (y.val:ℤ)+(z.val:ℤ) ≤ u := by exact_mod_cast hyz'
  have hz' (he : (G:ℤ)=1) : (c.val:ℤ)=0 := by
    have hGn : G=1 := by exact_mod_cast he
    exact_mod_cast hzero hGn
  have htest : if (G:ℤ)=1 then fourAt k u G H 0 ≤ 4*(E:ℤ)+3
      else max (fourAt k u G H (max 0 ((H:ℤ)-2*u)))
        (fourAt k u G H (min (k:ℤ) H)) ≤ 4*(E:ℤ)+3 := by
    by_cases hG1 : G=1
    · subst G
      simpa [endpointTest] using h
    · have hne : (G:ℤ)≠1 := by
        intro he
        apply hG1
        exact_mod_cast he
      simpa only [endpointTest,if_neg hG1,if_neg hne] using h
  have hb := schur_of_endpoints (k:ℤ) (u:ℤ) (G:ℤ) (H:ℤ) (E:ℤ)
    (c.val:ℤ) (x.val:ℤ) (y.val:ℤ) (z.val:ℤ)
    (by positivity) (by positivity) hG' (by positivity) hH'
    (by positivity) hc' hz' (by positivity) (by positivity) (by positivity)
    (by omega) (by omega) hxz'' hyz'' hsum htest
  rw [← StructuredClosedBudget.cast_cost k u G c.val x.val y.val z.val
    hG hc hx hxu hy hyu hzx hzy] at hb
  exact_mod_cast hb


end ResearchVerification.Friedland.SquareH2.ExactCostBridge

end

