import SelectedActualFlexibleV4Core2039

/- SOURCE candidate. The original accepted expanded lambda reach already
   gives arbitrary complex lambda-polynomial nonvanishing on the SAME
   actual fixed K,T fibre. No new rational deformation lemma required.
   Terminal depends only on fixed K (separate original raw guard), and
   summed B2 needs no pair-uniformity after this moving F. -/
namespace RectangularH3.PaperPencil
open Matrix Module LinearMap Submodule MvPolynomial
open scoped BigOperators
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

/-- A true nonzero square submatrix of a frame gives injectivity of
    that very frame. No independently chosen full-rank matrix assumed. -/
theorem qrActualFramePivotInjective2039 {E H:Type}
    [Fintype E] [Fintype H] [DecidableEq H]
    (F:Matrix E H ℂ) (row:H↪E) (pivot:(F.submatrix row id).det≠0):
    Function.Injective F.mulVec := by
  have hj:Function.Injective (F.submatrix row id).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr
      (Matrix.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr pivot))
  intro x y eq
  apply hj
  funext j
  exact congrFun eq (row j)

/-- Native actual fixed-fibre λ supply. Result includes the actual
    enlarged submodule Z′ and each ambient owner intersection (not
    a marginal arbitrary subspace). Exact dimension p/g retained. -/
theorem qrActualFixedFibreLambda2039
    {E I J L O:Type} [Fintype E] [Fintype I] [Fintype J] [Fintype L] [Fintype O]
    (K:I→Submodule ℂ (E→ℂ)) (T:I→Matrix E L ℂ)
    (hK:∀i,K i=ker (T i).transpose.mulVecLin)
    (Γ:Matrix O I ℂ) (f:∀i,K i) (k p0 w c p D:ℕ)
    (mode:paperPhysicalModes2135 K T k p0 (fun _=>w))
    (phys:paperPhysicalLayer2135 K T k p0 (fun _=>w) Γ f)
    (maxS:∀ Γ' f',paperPhysicalLayer2135 K T k p0 (fun _=>w) Γ' f'→
      finrank ℂ ↥(paperPhysicalS2135 T (paperLabelMatrix2135 K f'))≤
      finrank ℂ ↥(paperPhysicalS2135 T (paperLabelMatrix2135 K f)))
    (delta:1≤finrank ℂ ↥(ker (paperGammaMap1405 K Γ)))
    (count:Fintype.card O+c=Fintype.card I) (nonempty:Nonempty I) (pc:p0≤c)
    (R0:Matrix E J ℂ) (hR:range R0.mulVecLin=paperPhysicalS2135 T (paperLabelMatrix2135 K f))
    (dimP:finrank ℂ ↥(ker R0.transpose.mulVecLin)=p) (pe:p≤Fintype.card E)
    (dimD:D≤1+Fintype.card I*w-c*p)
    (q:MvPolynomial (Fin D×(Fin p→E)) ℂ) (hq:q≠0):
    ∃ (Z:Submodule ℂ (E→ℂ)) (A:Matrix E (Fin p) ℂ)
      (lam:Fin D→(Fin p→E)→ℂ),
      finrank ℂ Z=p ∧ range A.mulVecLin=Z ∧
      (∀i,finrank ℂ ↥(Z⊓K i)=p-w) ∧
      (∀d,∑s:Fin p→E,lam d s*(A.submatrix s id).det=0) ∧
      MvPolynomial.eval (fun t=>lam t.1 t.2) q≠0 := by
  classical
  let S0:=ker R0.transpose.mulVecLin
  obtain ⟨e,B,rangeA0⟩:=RectangularH3.SharedSpine.submodule_has_graph_chart
    (N:=Fin p) (P:=Fin (Fintype.card E-p)) S0
    (by simp only [Fintype.card_fin];exact dimP)
    (by simp only [Fintype.card_fin];omega)
  let A0:Matrix E (Fin p) ℂ:=(Matrix.fromRows 1 B).submatrix e.symm id
  let row:Fin p↪E:=Function.Embedding.inl.trans e.toEmbedding
  have norm:A0.submatrix row id=1:=by
    ext i j
    simp [A0,row]
  have dimD':Fintype.card (Fin D)≤1+Fintype.card I*w-
      c*finrank ℂ ↥(ker R0.transpose.mulVecLin):=by simpa only [Fintype.card_fin,dimP] using dimD
  obtain ⟨Γ',f',A,lam,phys',_,pivot,⟨n,S,hS,hA⟩,ann,ev⟩:=
    paper_actual_expanded_lambda_reach0257 K T hK Γ f k p0 w c mode phys maxS delta
      count nonempty pc R0 hR A0 row rangeA0 norm dimD' q hq
      (1:MvPolynomial (E×I) ℂ) (by simp)
  let Z:=ker S.transpose.mulVecLin
  have rankA : finrank ℂ ↥Z=p := by
    rw [←hA]
    have inj:Function.Injective A.mulVecLin:=qrActualFramePivotInjective2039 A row pivot
    have hker:ker A.mulVecLin=⊥:=LinearMap.ker_eq_bot.mpr inj
    have eq:=LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [hker,finrank_bot,Module.finrank_pi,Fintype.card_fin] at eq
    omega
  have weight(i:I):( (paperLabelMatrix2135 K f').transpose*T i).rank=w:=phys'.2.2.2 i
  refine ⟨Z,A,lam,rankA,hA,?_,ann,ev⟩
  intro i
  have dimC:=paper_actual_enlarged_owner_dim_p60 S T (paperLabelMatrix2135 K f') hS i
  change ((paperLabelMatrix2135 K f').transpose*T i).rank+
    finrank ℂ ↥((ker (T i).transpose.mulVecLin).comap Z.subtype)=finrank ℂ ↥Z at dimC
  rw [weight i,rankA,←hK i] at dimC
  have h:=paper_actual_intersection_dimension_p60 Z (fun _:Unit=>K i)
  have eq:finrank ℂ ↥((K i).comap Z.subtype)=finrank ℂ ↥(Z⊓K i):=by simpa using h
  change w+finrank ℂ ↥((K i).comap Z.subtype)=p at dimC
  rw [eq] at dimC
  omega

#print axioms qrActualFramePivotInjective2039
#print axioms qrActualFixedFibreLambda2039
end
end RectangularH3.PaperPencil
