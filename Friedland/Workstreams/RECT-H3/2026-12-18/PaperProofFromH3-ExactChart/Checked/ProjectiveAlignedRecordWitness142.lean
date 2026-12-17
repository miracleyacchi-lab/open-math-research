import ProjectiveRecordFrameWitness142

/-! At a normalized reference witness the rational readout recovers the
given genuine quotient times its actual retained/gauged reference section.
The determinant scales disappear algebraically rather than by identifying
two unrelated sampled quotient coordinates. -/
namespace RectangularH3.Projective
open Matrix LinearMap Module
noncomputable section
variable {K I A B C W T : Type*} [Field K]
  [Fintype I] [Fintype A] [Fintype B] [Fintype W]
  [DecidableEq A] [DecidableEq B] [DecidableEq W]

omit [Fintype I] [Fintype W] [DecidableEq W] in
theorem aligned_rawNormalizedFrame142 (F : NormalizedFrameData142 K I A B W T)
    (s : MarkedState141 K I A B C)
    (hx : normalizerA142 F s=F.refA) (hy : normalizerB142 F s=F.refB) :
    rawNormalizedQuotientFrame142 F s = normalizerDen142 F s •
      completedQuotientMatrix142 F.index (radialReadout141 s) F.quotientComp := by
  classical
  have hx' (j : I) : normalizedXNum142 F s j = (normalizerA142 F s).det • s.x j := by
    unfold normalizedXNum142
    rw [← hx,Matrix.mul_adjugate,Matrix.smul_mulVec,Matrix.one_mulVec]
  have hy' (j : I) : normalizedYNum142 F s j = (normalizerB142 F s).det • s.y j := by
    unfold normalizedYNum142
    rw [← hy,Matrix.mul_adjugate,Matrix.smul_mulVec,Matrix.one_mulVec]
  ext p q
  cases hq : F.index.symm q with
  | inl i =>
    simp only [rawNormalizedQuotientFrame142,Matrix.of_apply,hq,hx',hy',Pi.smul_apply,
      smul_eq_mul,completedQuotientMatrix142,Matrix.smul_apply,Matrix.submatrix_apply,
      id_eq,Matrix.fromCols_apply_inl,radialReadout141,normalizerDen142]
    ring
  | inr w =>
    simp only [rawNormalizedQuotientFrame142,Matrix.of_apply,hq,completedQuotientMatrix142,
      Matrix.smul_apply,Matrix.submatrix_apply,id_eq,Matrix.fromCols_apply_inr,smul_eq_mul]

omit [Fintype I] [Fintype W] [DecidableEq W] in
theorem aligned_normalizedRecord_recovers142
    (F : NormalizedFrameData142 K I A B W T) (s : MarkedState141 K I A B C)
    (Q : Matrix W (A × B) K)
    (hx : normalizerA142 F s=F.refA) (hy : normalizerB142 F s=F.refB)
    (ha : F.refA.det≠0) (hb : F.refB.det≠0)
    (hDet : (completedQuotientMatrix142 F.index (radialReadout141 s) F.quotientComp).det≠0)
    (hQ : Q * completedQuotientMatrix142 F.index (radialReadout141 s) F.quotientComp =
      quotientRows142 F.index) :
    normalizedRecordChart142 F s ∧
      ∀ w t, normalizedRecord142 F s (w,t)=(Q*F.sectionColumns) w t := by
  classical
  let N := rawNormalizedQuotientFrame142 F s
  let δ := normalizerDen142 F s
  have hδ : δ≠0 := by
    dsimp [δ,normalizerDen142]
    rw [hx,hy]
    exact mul_ne_zero ha hb
  have hB : N.det≠0 := by
    unfold N
    rw [aligned_rawNormalizedFrame142 F s hx hy,Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hδ) hDet
  have hNormChart : normalizedRecordChart142 F s := mul_ne_zero hδ hB
  refine ⟨hNormChart,?_⟩
  intro w t
  have hQS : Q*N=δ • quotientRows142 F.index := by
    unfold N
    rw [aligned_rawNormalizedFrame142 F s hx hy,Matrix.mul_smul,hQ]
  have hComp : Q*F.sectionColumns =
      (δ*N.det⁻¹) • ((quotientRows142 F.index * N.adjugate)*F.sectionColumns) := by
    have hf : N.det • Q = δ • (quotientRows142 F.index * N.adjugate) := by
      calc
        N.det • Q = Q*(N*N.adjugate) := by
          rw [Matrix.mul_adjugate,Matrix.mul_smul,Matrix.mul_one]
        _ = (Q*N)*N.adjugate := by rw [Matrix.mul_assoc]
        _ = _ := by rw [hQS,Matrix.smul_mul]
    have hs := congrArg (fun M : Matrix W (A × B) K => N.det⁻¹ • M) hf
    rw [smul_smul,inv_mul_cancel₀ hB,one_smul,smul_smul,mul_comm N.det⁻¹ δ] at hs
    rw [hs,Matrix.smul_mul]
  have hcomp := congrFun (congrFun hComp w) t
  rw [Matrix.smul_apply,smul_eq_mul,Matrix.mul_assoc,quotient_rows_fromColumns142] at hcomp
  rw [hcomp]
  change (δ*N.det)⁻¹*(δ^2*(N.adjugate*F.sectionColumns) (F.index (.inr w)) t) = _
  field_simp

#print axioms aligned_normalizedRecord_recovers142
end
end RectangularH3.Projective
