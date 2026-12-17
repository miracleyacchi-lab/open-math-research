import ProjectiveAlignedRecordWitness142
import ProjectiveDominantAfterRadials108

/-! Realize an existing descended PROJECTIVE_RECORD witness as a value
of the explicit normalized quotient chart, with actual outside products
rather than arbitrary non-radial form columns. -/
namespace RectangularH3.Projective
open Matrix LinearMap Module
noncomputable section
variable {K H L C R W J : Type*} [Field K]
  [Fintype H] [Fintype L] [Fintype C] [Fintype R] [Fintype W]
  [DecidableEq H] [DecidableEq L] [DecidableEq C] [DecidableEq R] [DecidableEq W]

/-- The selected marks are literally the required first-coordinate vectors
and the prescribed columns of the invertible second basis. -/
def normalizedWitnessMarks142 (es : H ↪ C) (Y : Matrix C C K)
    (x : R → Axis H L → K) (y : R → C → K) :
    MarkedState141 K (H ⊕ R) (Axis H L) C J :=
  ⟨Sum.elim (fun h => Pi.single (.inl h) 1) x,Sum.elim (fun h => Y.col (es h)) y,0,0⟩

private def witnessSelectedB142 (es : H ↪ C) (j : C) : Option (H⊕R) :=
  if h : j ∈ Set.range es then some (.inl (Classical.choose h)) else none

def witnessFrameData142 (es : H ↪ C) (Y : Matrix C C K)
    (e : (H ⊕ R) ⊕ W ≃ Rim H L C)
    (F : Matrix (Rim H L C) W K)
    (V : Matrix (Rim H L C) (Retained (radialMarks (L:=L) es)) K) :
    NormalizedFrameData142 K (H⊕R) (Axis H L) C W (Retained (radialMarks (L:=L) es)) :=
  ⟨Sum.elim (fun h => some (.inl h)) (fun _ => none),witnessSelectedB142 es,e,
    1,Y,1,Y,F,V⟩

/-- Keep the exact reference/gauge certificate for later common-cell
readout after promotion changes the physical mark coordinates. -/
def CertifiedReferenceFrame142 (es : H ↪ C) (Y : Matrix C C K)
    (D : NormalizedFrameData142 K (H⊕R) (Axis H L) C W (Retained (radialMarks (L:=L) es))) : Prop :=
  D.refA=1 ∧ D.refB=Y ∧
  (∀ h : H, D.pickA (.inl h)=some (.inl h) ∧ D.pickB (es h)=some (.inl h)) ∧
  ∃ G : Matrix (Rim H L C) (Rim H L C) K, allowedRows es Y G ∧ (1+G).det≠0 ∧
    D.sectionColumns=(1+G)*retainedSection es Y

omit [Fintype R] [Fintype W] [DecidableEq R] [DecidableEq W] in
theorem witnessFrameData_certified142 (es : H ↪ C) (Y : Matrix C C K)
    (e : (H ⊕ R) ⊕ W ≃ Rim H L C)
    (F : Matrix (Rim H L C) W K)
    (G : Matrix (Rim H L C) (Rim H L C) K)
    (hG : allowedRows es Y G) (hI : (1+G).det≠0) :
    CertifiedReferenceFrame142 es Y (witnessFrameData142 es Y e F ((1+G)*retainedSection es Y)) := by
  classical
  refine ⟨rfl,rfl,fun h => ⟨rfl,?_⟩,G,hG,hI,rfl⟩
  have hm : es h∈Set.range es := ⟨h,rfl⟩
  change witnessSelectedB142 es (es h)=some (.inl h)
  rw [witnessSelectedB142,dif_pos hm]
  apply congrArg (fun j : H => some (Sum.inl j : H⊕R))
  exact es.injective (Classical.choose_spec hm)

omit [Fintype L] [Fintype C] [Fintype R] [Fintype W] [DecidableEq R] [DecidableEq W] in
theorem witness_normalizers_aligned142 (es : H ↪ C) (Y : Matrix C C K)
    (e : (H ⊕ R) ⊕ W ≃ Rim H L C) (x : R → Axis H L → K) (y : R → C → K)
    (F : Matrix (Rim H L C) W K)
    (V : Matrix (Rim H L C) (Retained (radialMarks (L:=L) es)) K) :
    let D := witnessFrameData142 es Y e F V
    let s := normalizedWitnessMarks142 (J:=J) es Y x y
    normalizerA142 D s=D.refA ∧ normalizerB142 D s=D.refB := by
  classical
  constructor
  · ext a (h|l)
    · simp [normalizerA142,normalizationMatrix142,witnessFrameData142,
        normalizedWitnessMarks142,Matrix.of_apply,Matrix.one_apply,Pi.single_apply]
    · rfl
  · ext b j
    by_cases hj : j∈Set.range es
    · simp only [normalizerB142,normalizationMatrix142,witnessFrameData142,witnessSelectedB142,
        normalizedWitnessMarks142,Matrix.of_apply,dif_pos hj,Sum.elim_inl,Matrix.col_apply]
      rw [Classical.choose_spec hj]
    · simp only [normalizerB142,normalizationMatrix142,witnessFrameData142,witnessSelectedB142,
        Matrix.of_apply,dif_neg hj]

omit [Fintype H] [Fintype L] [Fintype C] [Fintype R] [DecidableEq C] [DecidableEq R] in
private theorem true_radial_of_normalized_record142 (es : H ↪ C) (Y : Matrix C C K)
    (sel : R ↪ Rim H L C) (B : Matrix (Rim H L C) (Rim H L C) K)
    (x : R → Axis H L → K) (y : R → C → K)
    (h : ∀ j, B.col (sel j) = product (x j) (y j)) :
    radialReadout141 (normalizedWitnessMarks142 (J:=J) es Y x y) =
      Matrix.fromCols (markedProducts es Y) (B.submatrix _root_.id sel) := by
  classical
  ext ⟨a,b⟩ (i|j)
  · simp [radialReadout141,normalizedWitnessMarks142,Matrix.of_apply,Matrix.fromCols,
      Matrix.col_apply,markedProducts_apply,Pi.single_apply,ite_mul]
  · exact (congrFun (h j) (a,b)).symm

omit [Fintype W] [DecidableEq W] in
private theorem descended_kernel_is_true_radials142 (es : H ↪ C) (Y : Matrix C C K)
    (sel : R ↪ Rim H L C) (B : Matrix (Rim H L C) (Rim H L C) K)
    (Q : Matrix W (Rim H L C) K)
    (hKer : ∀ v, Q*ᵥv=0 ↔
      ∃ (s : Rim H L C → K) (u : H → K),
      (∀ i, i∉Set.range sel → s i=0) ∧ B*ᵥs+markedProducts es Y*ᵥu=v) :
    LinearMap.ker Q.mulVecLin =
      LinearMap.range (Matrix.fromCols (markedProducts es Y) (B.submatrix _root_.id sel)).mulVecLin := by
  classical
  let Rad := Matrix.fromCols (markedProducts es Y) (B.submatrix _root_.id sel)
  rw [show (Matrix.fromCols (markedProducts es Y) (B.submatrix _root_.id sel))=Rad from rfl]
  apply le_antisymm
  · intro v hv
    obtain ⟨s,u,hs,hu⟩ := (hKer v).mp (LinearMap.mem_ker.mp hv)
    rw [← hu]
    apply Submodule.add_mem
    · have hex : B *ᵥ s = ∑ z, s z • B.col z := by
        funext p
        simp only [Matrix.mulVec,dotProduct,Finset.sum_apply,Matrix.col_apply,Pi.smul_apply,smul_eq_mul]
        exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
      rw [hex]
      apply Submodule.sum_mem
      intro z _
      by_cases hz : z∈Set.range sel
      · obtain ⟨j,rfl⟩ := hz
        apply Submodule.smul_mem
        refine ⟨Pi.single (.inr j) 1,?_⟩
        rw [Matrix.mulVecLin_apply,Matrix.mulVec_single_one]
        rfl
      · rw [hs z hz,zero_smul]
        exact Submodule.zero_mem _
    · refine ⟨Sum.elim u 0,?_⟩
      rw [Matrix.mulVecLin_apply,show Rad=Matrix.fromCols _ _ from rfl,
        Matrix.fromCols_mulVec_sumElim,Matrix.mulVec_zero,add_zero]
  · rw [Matrix.range_mulVecLin]
    apply Submodule.span_le.mpr
    rintro v ⟨i,rfl⟩
    apply LinearMap.mem_ker.mpr
    apply (hKer _).mpr
    rcases i with i|j
    · refine ⟨0,Pi.single i 1,by simp,?_⟩
      rw [Matrix.mulVec_zero,zero_add,Matrix.mulVec_single_one]
      rfl
    · refine ⟨Pi.single (sel j) 1,0,?_,?_⟩
      · intro p hp
        have hn : p≠sel j := fun h => hp ⟨j,h.symm⟩
        simp [hn]
      · rw [Matrix.mulVec_zero,add_zero,Matrix.mulVec_single_one]
        rfl

theorem concrete_descended_record_witness142
    (es : H ↪ C) (Y : Matrix C C K) (hY : Y.det≠0)
    (sel : R ↪ Rim H L C) (e : (H⊕R)⊕W ≃ Rim H L C)
    (record : W × Retained (radialMarks (L:=L) es) → K)
    (hR : record ∈ descendedRecordSet es sel Y W) :
    ∃ (F : NormalizedFrameData142 K (H⊕R) (Axis H L) C W (Retained (radialMarks (L:=L) es)))
      (s : MarkedState141 K (H⊕R) (Axis H L) C J),
      s.f=0 ∧ CertifiedReferenceFrame142 es Y F ∧ normalizedRecordChart142 F s ∧ normalizedRecord142 F s=record := by
  classical
  obtain ⟨B,_,G,Q,_,hB,hQ,hKer,hG,hGdet,hRecord⟩ := hR
  choose x y hxy using hB
  let s := normalizedWitnessMarks142 (J:=J) es Y x y
  have hKer' : LinearMap.ker Q.mulVecLin = LinearMap.range (radialReadout141 s).mulVecLin := by
    rw [show radialReadout141 s=Matrix.fromCols (markedProducts es Y) (B.submatrix _root_.id sel) from
      true_radial_of_normalized_record142 es Y sel B x y hxy]
    exact descended_kernel_is_true_radials142 es Y sel B Q hKer
  obtain ⟨F,hF,hFQ⟩ := exists_quotient_matrix_completion142 e (radialReadout141 s) Q hQ hKer'
  let V := (1+G)*retainedSection es Y
  let D := witnessFrameData142 es Y e F V
  obtain ⟨hx,hy⟩ := witness_normalizers_aligned142 (J:=J) es Y e x y F V
  obtain ⟨hc,hrec⟩ := aligned_normalizedRecord_recovers142 D s Q hx hy
    (by change (1:Matrix (Axis H L) (Axis H L) K).det≠0; simp) hY hF hFQ
  refine ⟨D,s,rfl,witnessFrameData_certified142 es Y e F G hG hGdet,hc,?_⟩
  funext ⟨i,t⟩
  rw [hrec i t]
  have h := hRecord i t
  rw [Matrix.mul_assoc] at h
  exact h.symm

#print axioms concrete_descended_record_witness142
end
end RectangularH3.Projective
