import QROverlapDepChartCoreV7_2039

/- SOURCE ONLY. Exact native graph/frame witnesses supply the row pivots
   used by the polynomial charts. A pivot inverse is an instantiated
   free variable, never a new free parameter. -/
namespace FAHall2039
open Matrix LinearMap Module Submodule
open scoped BigOperators
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000

/-- Literal normalized frame from the exact coordinate decomposition.
    Matrix/function alias is made explicit before the native theorem. -/
theorem qrGraphFrameRing_eq_fromRows2039 {E H Z:Type} [DecidableEq H]
    (e:H⊕Z≃E) (B:Matrix Z H ℂ) :
    qrGraphFrameRing2039 e B=(Matrix.fromRows (1:Matrix H H ℂ) B).submatrix e.symm _root_.id :=by
  ext i h
  change (match e.symm i with
    | .inl j=>if j=h then 1 else 0
    | .inr z=>B z h)=(Matrix.fromRows (1:Matrix H H ℂ) B) (e.symm i) h
  rcases hi:e.symm i with j|z
  · change (if j=h then 1 else 0)=(1:Matrix H H ℂ) j h
    simp only [Matrix.one_apply]
  · rfl

/-- Exact original physical graph chart, not a new arbitrary frame. -/
theorem qrGraphFrameRing_eq_original2039 {E H Z:Type} [DecidableEq H]
    (e:H⊕Z≃E) (B:Matrix Z H ℂ) :
    qrGraphFrameRing2039 e B=RectangularH3.PaperPencil.paperGraphFrame1442 e (fun z h=>B z h) :=
  (qrGraphFrameRing_eq_fromRows2039 e B).trans
    (RectangularH3.PaperPencil.paperGraphFrame_eq1442 e (fun z h=>B z h)).symm

/-- Existing true submodule graph chart; no choice of an arbitrary
    moving plane in place of the given owner space. -/
theorem qrSubmoduleGraph2039 {E H Z:Type} [Fintype E] [Fintype H] [Fintype Z]
    [DecidableEq E] [DecidableEq H]
    (S:Submodule ℂ (E→ℂ)) (dim:finrank ℂ S=Fintype.card H)
    (card:Fintype.card E=Fintype.card H+Fintype.card Z) :
    ∃ (e:H⊕Z≃E) (B:Matrix Z H ℂ),
      range (qrGraphFrameRing2039 e B).mulVecLin=S := by
  obtain ⟨e,B,h⟩:=RectangularH3.SharedSpine.submodule_has_graph_chart S dim card
  refine ⟨e,B,?_⟩
  exact (congrArg (fun M:Matrix E H ℂ=>range M.mulVecLin)
    (qrGraphFrameRing_eq_fromRows2039 e B)).trans h

/-- Full row rank of the actual constraint matrix gives an actual
    nonzero coordinate pivot, by the existing graph frame theorem on
    its transpose. -/
theorem qrConstraintPivot2039 {E I J:Type} [Fintype E] [Fintype I] [Fintype J]
    [DecidableEq E] [DecidableEq I]
    (C:Matrix I E ℂ) (li:Function.Injective C.transpose.mulVec)
    (card:Fintype.card E=Fintype.card I+Fintype.card J) :
    ∃e:I⊕J≃E,(splitPivot2039 e C).det≠0 := by
  obtain ⟨e,B,D,unitD,eq⟩:=RectangularH3.SharedSpine.exists_graph_frame C.transpose li card
  refine ⟨e,?_⟩
  have h:splitPivot2039 e C=D.transpose:=by
    ext i j
    have h:=congrFun (congrFun eq (e (.inl j))) i
    change C i (e (.inl j))=_ at h
    simp [Matrix.mul_apply,Matrix.one_apply] at h
    exact h
  rw [h,Matrix.det_transpose]
  exact ((Matrix.isUnit_iff_isUnit_det D).mp unitD).ne_zero

/-- If an actual vector satisfies full-row-rank equations, it belongs
    to the finite coordinate pivot chart, with exactly |J| free entries. -/
theorem qrActualRowChart2039 {E I J:Type} [Fintype E] [Fintype I] [Fintype J]
    [DecidableEq E] [DecidableEq I]
    (C:Matrix I E ℂ) (v:E→ℂ) (li:Function.Injective C.transpose.mulVec)
    (card:Fintype.card E=Fintype.card I+Fintype.card J)
    (ann:C.mulVec v=0) :
    ∃(e:I⊕J≃E)(y:Matrix J Unit ℂ),
      ∀x,v x=splitRowChart2039 e C y x () := by
  obtain ⟨e,piv⟩:=qrConstraintPivot2039 C li card
  let X:Matrix E Unit ℂ:=fun x _=>v x
  have hx:C*X=0:=by
    ext i j
    change (∑z:E,C i z*v z)=0
    exact congrFun ann i
  obtain ⟨y,eq⟩:=splitRowChart_cover2039 e C X piv hx
  exact ⟨e,y,fun x=>congrFun (congrFun eq x) ()⟩

#print axioms qrGraphFrameRing_eq_fromRows2039
#print axioms qrGraphFrameRing_eq_original2039
#print axioms qrSubmoduleGraph2039
#print axioms qrConstraintPivot2039
#print axioms qrActualRowChart2039
end
end FAHall2039
