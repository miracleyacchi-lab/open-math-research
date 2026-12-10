import ResearchVerification.Friedland.SquareH2.SelectedSchurPivot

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

#print axioms normal_rank
#print axioms expanded_rank

end ResearchVerification.Friedland.SquareH2.ZeroCornerStripRank
