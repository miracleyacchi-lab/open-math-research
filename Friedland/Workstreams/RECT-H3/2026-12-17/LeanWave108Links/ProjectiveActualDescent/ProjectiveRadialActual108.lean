import ProjectiveRadialDense108
/-! The row changes already allowed by FOLDED_CROSSES fix the selected
radials. Composing the two explicit quotient maps therefore removes the
actual selected products, not auxiliary independently sampled vectors. -/
namespace RectangularH3.Projective
open Matrix
noncomputable section
set_option linter.unusedSectionVars false

variable {K H L C W R : Type*} [Field K] [Fintype H] [Fintype L] [Fintype C]
  [Fintype W] [DecidableEq H] [DecidableEq L] [DecidableEq C] [DecidableEq W]

/-- The k marked cells, inside the common domain before radial reduction. -/
def radialMarks (es : H ↪ C) : H ↪ RecordDomain H L C :=
  ⟨fun h => .inl (h,es h),fun _ _ h => (Prod.mk.inj (Sum.inl.inj h)).1⟩

def markedProducts (es : H ↪ C) (Y : Matrix C C K) : Matrix (Rim H L C) H K :=
  (recordSection es Y).submatrix id (radialMarks es)

@[simp] theorem markedProducts_apply (es : H ↪ C) (Y : Matrix C C K)
    (a : Axis H L) (j : C) (h : H) :
    markedProducts es Y (a,j) h = if a = .inl h then Y j (es h) else 0 := rfl

private theorem gauge_marks_zero (es : H ↪ C) (Y : Matrix C C K)
    (G : Matrix (Rim H L C) (Rim H L C) K) (hG : allowedRows es Y G) :
    G * markedProducts (L:=L) es Y = 0 := by
  classical
  ext ⟨a,c⟩ h
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_sum_type]
  simp only [markedProducts_apply,reduceCtorEq,ite_false,mul_zero,Finset.sum_const_zero,
    add_zero,Matrix.zero_apply,Sum.inl.injEq]
  rw [Finset.sum_comm]
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  by_cases ha : a = .inl h
  · subst a
    exact hG.2 h c h
  · apply Finset.sum_eq_zero
    intro j _
    rw [hG.1 (a,c) (.inl h,j) (by
      intro h' hh
      exact ha (hh.1.trans (congrArg Sum.inl (Sum.inl.inj hh.2)).symm)),zero_mul]

private theorem record_restrict_mul {I J T S : Type*} [Fintype J]
    (M : Matrix I J K) (N : Matrix J T K) (f : S → T) :
    (M*N).submatrix id f = M * N.submatrix id f := by
  simpa only [Matrix.submatrix_id_id] using Matrix.submatrix_mul M N id id f Function.bijective_id

theorem allowed_preserve_marked (es : H ↪ C) (Y : Matrix C C K)
    (G : Matrix (Rim H L C) (Rim H L C) K) (hG : allowedRows es Y G) :
    (1+G)*markedProducts (L:=L) es Y = markedProducts es Y := by
  rw [Matrix.add_mul,Matrix.one_mul,gauge_marks_zero es Y G hG,add_zero]

private theorem selected_real (es : H ↪ C) (Y : Matrix C C K)
    (Q : Matrix W (Rim H L C) K) (G : Matrix (Rim H L C) (Rim H L C) K)
    (hG : allowedRows es Y G) (y : W × RecordDomain H L C → K)
    (hy : ∀ w t, y (w,t) = (Q*(1+G)*recordSection es Y : Matrix W (RecordDomain H L C) K) w t) :
    selectedImages (radialMarks es) y = Q * markedProducts es Y := by
  have hh : selectedImages (radialMarks es) y =
      (Q*(1+G)*recordSection es Y).submatrix id (radialMarks es) := by
    ext w h
    exact hy w (radialMarks es h)
  rw [hh,Matrix.mul_assoc,record_restrict_mul,record_restrict_mul,
    show (recordSection es Y).submatrix id (radialMarks es) = markedProducts (L:=L) es Y by rfl,
    allowed_preserve_marked es Y G hG]

variable {V : Type*} [Fintype V]

private theorem exact_composite (es : H ↪ C) (sel : R ↪ Rim H L C)
    (Y : Matrix C C K) (B J G : Matrix (Rim H L C) (Rim H L C) K)
    (Q : Matrix W (Rim H L C) K)
    (hBJ : B*J=1) (hker : ∀ s, Q *ᵥ (B *ᵥ s) = 0 ↔ ∀ i, i ∉ Set.range sel → s i=0)
    (hG : allowedRows es Y G) (e : H ⊕ V ≃ W) (y : W × RecordDomain H L C → K)
    (hy : ∀ w t, y (w,t) = (Q*(1+G)*recordSection es Y : Matrix W (RecordDomain H L C) K) w t)
    (hfr : (radialFrame (radialMarks es) e y).det ≠ 0) (v : Rim H L C → K) :
    (radialProjection (radialMarks es) e y * Q) *ᵥ v = 0 ↔
      ∃ (s : Rim H L C → K) (u : H → K), (∀ i, i ∉ Set.range sel → s i=0) ∧
        B *ᵥ s + markedProducts es Y *ᵥ u = v := by
  let A := markedProducts (L:=L) es Y
  have hM := selected_real es Y Q G hG y hy
  rw [← Matrix.mulVec_mulVec,radial_projection_exact _ _ _ hfr,hM]
  constructor
  · rintro ⟨u,hu⟩
    let s := J *ᵥ (v - A *ᵥ u)
    have hs : B *ᵥ s = v - A *ᵥ u := by
      rw [show s = J *ᵥ (v-A*ᵥu) by rfl,Matrix.mulVec_mulVec,hBJ,Matrix.one_mulVec]
    refine ⟨s,u,(hker s).mp ?_,?_⟩
    · rw [hs,Matrix.mulVec_sub,Matrix.mulVec_mulVec,show A = markedProducts es Y by rfl,hu,sub_self]
    · rw [hs,sub_add_cancel]
  · rintro ⟨s,u,hs,rfl⟩
    refine ⟨u,?_⟩
    rw [Matrix.mulVec_add,(hker s).mpr hs,zero_add,Matrix.mulVec_mulVec]

/-- The chart output consists of true quotients by *both* kinds of marked
rank-one product. The same outside basis and the same row gauge are
used in every output. -/
def retainedSection (es : H ↪ C) (Y : Matrix C C K) :
    Matrix (Rim H L C) (Retained (radialMarks (L:=L) es)) K :=
  (recordSection es Y).submatrix id (fun t : Retained (radialMarks (L:=L) es) => t.val)

def descendedRecordSet (es : H ↪ C) (sel : R ↪ Rim H L C)
    (Y : Matrix C C K) (V : Type*) : Set (V × Retained (radialMarks (L:=L) es) → K) :=
  { z | ∃ B J G : Matrix (Rim H L C) (Rim H L C) K, ∃ S : Matrix V (Rim H L C) K,
      B*J = 1 ∧ productColumns sel B ∧ Function.Surjective S.mulVec ∧
      (∀ v, S *ᵥ v = 0 ↔ ∃ (s : Rim H L C → K) (u : H → K),
        (∀ i, i ∉ Set.range sel → s i=0) ∧ B *ᵥ s + markedProducts es Y *ᵥ u = v) ∧
      allowedRows es Y G ∧ (1+G).det ≠ 0 ∧
      ∀ i t, z (i,t) = (S*(1+G)*retainedSection es Y :
        Matrix V (Retained (radialMarks (L:=L) es)) K) i t }

theorem descent_is_genuine (es : H ↪ C) (sel : R ↪ Rim H L C)
    (Y : Matrix C C K) (e : H ⊕ V ≃ W) (y : W × RecordDomain H L C → K)
    (hy : y ∈ genuineRecordSet es sel Y W) (hf : (radialFrame (radialMarks es) e y).det ≠ 0) :
    (fun (i,t) => radialRecord (radialMarks es) e y i t) ∈ descendedRecordSet es sel Y V := by
  classical
  obtain ⟨B,J,G,Q,hBJ,hB,hQ,hker,hG,hGdet,hRy⟩ := hy
  let P := radialProjection (radialMarks es) e y
  refine ⟨B,J,G,P*Q,hBJ,hB,?_,exact_composite es sel Y B J G Q hBJ hker hG e y hRy hf,
    hG,hGdet,?_⟩
  · intro v
    obtain ⟨u,hu⟩ := radial_projection_onto (radialMarks es) e y hf v
    obtain ⟨w,hw⟩ := hQ u
    refine ⟨w,?_⟩
    rw [← Matrix.mulVec_mulVec,show Q *ᵥ w = u from hw,show P *ᵥ u = v from hu]
  · intro i t
    have h : (of fun (w : W) (t : Retained (radialMarks (L:=L) es)) => y (w,t.val)) =
        (Q*(1+G)) * retainedSection es Y := by
      unfold retainedSection
      rw [← record_restrict_mul]
      ext w t
      exact hRy w t.val
    change (P * of (fun w t => y (w,t.val)) : Matrix V (Retained (radialMarks (L:=L) es)) K) i t = _
    rw [h,← Matrix.mul_assoc,← Matrix.mul_assoc]

theorem descended_record_dense [Infinite K]
    (es : H ↪ C) (sel : R ↪ Rim H L C) (Y : Matrix C C K) (e : H ⊕ V ≃ W)
    (h : ∀ f : MvPolynomial (W × RecordDomain H L C) K, f ≠ 0 →
      ∃ y ∈ genuineRecordSet es sel Y W,MvPolynomial.eval y f ≠ 0)
    (f : MvPolynomial (V × Retained (radialMarks (L:=L) es)) K) (hf : f ≠ 0) :
    ∃ z ∈ descendedRecordSet es sel Y V,MvPolynomial.eval z f ≠ 0 := by
  obtain ⟨y,hy,hd,he⟩ := radial_descent_dense (radialMarks es) e _ h f hf
  exact ⟨_,descent_is_genuine es sel Y e y hy hd,he⟩

#print axioms descent_is_genuine
#print axioms descended_record_dense
end
end RectangularH3.Projective
