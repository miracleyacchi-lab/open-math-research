import QRLayoutSampleLiftV5_2039
import FBLocalAmbientEmbeddingV3

/- Generic true local interpolation -> actual global tagged slice.
   Adaptation of original V4 actual-slice argument to all QR block
   widths/marked counts. Every selected coefficient has its genuine
   original global source and receiver cells and physical owner; true
   shared common polynomial variables are used. -/
namespace RectangularH3.FAOriginalQR2039
open Matrix MvPolynomial RectangularH3.FBOriginalV24
open scoped BigOperators
noncomputable section
variable {a b r k u:ℕ} (L:QRLayout2039 a b r k u)
variable (hk:2≤k) (hf:∀i,0<L.width i-qrMarked2039 i) (i j:QRBlock k u)
local notation "p" => qrLayoutPairSpec2039 L hk hf i j
local notation "AX" => qrAxisAE2039 L
local notation "BX" => qrAxisBE2039 L
local notation "AE" => qrLayoutPairAE2039 L hk i j
local notation "BS" => qrLocalCol2039 L i
local notation "BD" => qrLocalCol2039 L j
local notation "PC" => physicalPrivateCell AX BX
local notation "FC" => physicalFreeCell AX BX
local notation "OA" => qrOwnerA2039 L
local notation "OB" => qrOwnerB2039 L
local notation "Var" => BlockFactorVars (qrOrdLabels2039 L) (Fin a) (Fin b)

def qrPairSourceEmbedding2039 : QRLOsrc2039 p↪qrOrdLabels2039 L where
  toFun:=qrPairSrcOrd2039 L hk hf i j
  inj' := fun _ _ h=>(qrPairSrcOrdE2039 L hk hf i j).injective (Subtype.ext h)

def qrPairTargetEmbedding2039 : QRLD2039 p↪(Fin a×Fin b) where
  toFun:=qrPairTarget2039 L hk hf i j
  inj' := qrPairTarget_inj2039 L hk hf i j

local notation "OS" => qrPairSourceEmbedding2039 L hk hf i j
local notation "Tgt" => qrPairTargetEmbedding2039 L hk hf i j

theorem qrLocalIntoGlobalSlice2039 (D:QRLocalFactors2039 p)
    (onto:Function.Surjective (augmentMatrix (qrlocalA p D) (qrlocalB p D) (qrlocalCorr p D)).mulVec):
    QRLocalAmbientOffer2039 L (i,j) := by
  classical
  obtain ⟨x,hx,hy,hxr,hyr⟩:=qrLayoutPairSample2039 L hk hf i j D
  let X:qrOrdLabels2039 L→Fin a→ℂ:=fun o a0=>eval x (qrXPoly2039 L o a0)
  let Y:qrOrdLabels2039 L→Fin b→ℂ:=fun o b0=>eval x (qrYPoly2039 L o b0)
  let RX:Fin r→Fin a→ℂ:=fun l a0=>eval x (qrRadialXPoly2039 L l a0)
  let RY:Fin r→Fin b→ℂ:=fun l b0=>eval x (qrRadialYPoly2039 L l b0)
  have hxOS (l:QRLOsrc2039 p) (a0:QRLA2039 p): X (OS l) (AE a0)=D.X l a0 := hx l a0
  have hyOS (l:QRLOsrc2039 p) (b0:QRLBsrc2039 p):Y (OS l) (BS b0)=D.Y l b0 := hy l b0
  have hxDirect (l:QRLOsrc2039 p) (a0:QRLA2039 p):X (qrPairSrcOrd2039 L hk hf i j l) (AE a0)=D.X l a0 := hx l a0
  have hyDirect (l:QRLOsrc2039 p) (b0:QRLBsrc2039 p):Y (qrPairSrcOrd2039 L hk hf i j l) (BS b0)=D.Y l b0 := hy l b0
  have aRead (o:QRLOsrc2039 p) (t:QRLU2039 p):qrlocalA p D o t=
      ambientFree X Y FC (OS o) (qrPairFreeLabel2039 L hk hf i j t):=by
    rw [ambientFree,qrPairFreeLabel_read2039]
    change D.X o (qrlocalFreeA p t)*D.Y o (qrlocalFreeB p t)=X (OS o) (AE (qrlocalFreeA p t))*Y (OS o) (BS (qrlocalFreeB p t))
    exact congrArg₂ (·*·) (hxOS o (qrlocalFreeA p t)).symm (hyOS o (qrlocalFreeB p t)).symm
  have bRead (l:QRLP2039 p) (t:QRLD2039 p):qrlocalB p D l t=
      ambientRadial RX RY (qrPairRadLabel2039 L hk hf i j l) (Tgt t):=by
    by_cases h:l.val<qrlNr p
    · simp [qrlocalB,h,ambientRadial,RX,RY,qrPairRadLabel2039,qrRadialXPoly2039,qrRadialYPoly2039,
        qrPairTargetEmbedding2039,qrPairTarget2039]
      exact congrArg₂ (·*·) (hxr ⟨l.val,h⟩ (qrlocalRecvA p t)).symm (hyr ⟨l.val,h⟩ (qrlocalRecvB p t)).symm
    · have hm:qrMarked2039 j=1:=by
        have hl:=l.isLt
        have bit:=(qrl_shape_gates p).2.2.2.2.1
        change qrMarked2039 j≤1 at bit
        change l.val<qrlNr p+qrMarked2039 j at hl
        omega
      have qa:AE (qrlocalRecvA p t)=AX (.inl (qrBlockMarkOf2039 j hm)) ↔
          qrlocalRecvA p t=⟨qrlCp p,(qrl_shape_gates p).2.2.2.2.2.2.1⟩:=by
        rw [←qrPairTargetMarkedA2039 L hk hf i j hm]
        exact (AE).injective.eq_iff
      have qb:BD (qrlocalRecvB p t)=BX (.inl (qrBlockMarkOf2039 j hm)) ↔
          (qrlocalRecvB p t).val=0:=by
        rw [←qrLayoutMarkB_read2039 L j hm ⟨0,(qrl_shape_gates p).2.2.1⟩ rfl]
        exact (qrLocalCol_inj2039 L j).eq_iff.trans Fin.ext_iff
      have z:=qrLocalMarkedCell2039 p t
      by_cases ht:t.val=qrlCp p*(qrlt p).width
      · have hh:=z.mpr ht
        have ea:=qa.mpr hh.1
        have eb:=qb.mpr hh.2
        simp [qrlocalB,h,ht,ambientRadial,RX,RY,qrPairRadLabel2039,qrRadialXPoly2039,qrRadialYPoly2039,
          qrPairTargetEmbedding2039,qrPairTarget2039,ea,eb]
      · have hh:¬(qrlocalRecvA p t=⟨qrlCp p,(qrl_shape_gates p).2.2.2.2.2.2.1⟩ ∧
          (qrlocalRecvB p t).val=0):=fun e=>ht (z.mp e)
        by_cases ea:AE (qrlocalRecvA p t)=AX (.inl (qrBlockMarkOf2039 j hm))
        · have eb:BD (qrlocalRecvB p t)≠BX (.inl (qrBlockMarkOf2039 j hm)):=fun e=>hh ⟨qa.mp ea,qb.mp e⟩
          simp [qrlocalB,h,ht,ambientRadial,RX,RY,qrPairRadLabel2039,qrRadialXPoly2039,qrRadialYPoly2039,
            qrPairTargetEmbedding2039,qrPairTarget2039,ea,eb]
        · simp [qrlocalB,h,ht,ambientRadial,RX,RY,qrPairRadLabel2039,qrRadialXPoly2039,qrRadialYPoly2039,
            qrPairTargetEmbedding2039,qrPairTarget2039,ea]
  have cRead (v:QRLCorr2039 p) (o:QRLOsrc2039 p) (t:QRLD2039 p):qrlocalCorr p D v o t=
      ambientCorrection X Y PC OA OB (qrPairCorrection2039 L hk hf i j v) (OS o) (Tgt t):=by
    rcases v with ob|(oa|(pb|pa))
    · have oe:OS o=qrPairSrcOrd2039 L hk hf i j ob.1↔o=ob.1:=(OS).injective.eq_iff
      have be:BD (qrlocalRecvB p t)=BD ob.2↔qrlocalRecvB p t=ob.2:=(qrLocalCol_inj2039 L j).eq_iff
      simp [qrlocalCorr,qrPairCorrection2039,ambientCorrection,qrPairTargetEmbedding2039,
        qrPairTarget2039,oe,be,hxDirect]
    · let b0:QRLBsrc2039 p:=⟨(qrlocalRecvB p t).val,by
        have eq:=(qrl_shape_gates p).2.2.2.2.2.2.2 oa.property
        have hz:=(qrlocalRecvB p t).isLt
        exact lt_of_lt_of_le hz (le_of_eq (congrArg QRBlockShape2039.width eq).symm)⟩
      have bEq:BS b0=BD (qrlocalRecvB p t):=
        qrLayoutSameB2039 L hk hf i j oa.property b0 _ rfl
      have oe:OS o=qrPairSrcOrd2039 L hk hf i j oa.val.1↔o=oa.val.1:=(OS).injective.eq_iff
      have ae:AE (qrlocalRecvA p t)=AE oa.val.2↔qrlocalRecvA p t=oa.val.2:=(AE).injective.eq_iff
      simp [qrlocalCorr,qrPairCorrection2039,ambientCorrection,qrPairTargetEmbedding2039,
        qrPairTarget2039,←bEq,oe,ae,hyDirect,b0]
    · have ae:AE (qrlocalRecvA p t)=AE (qrlocalPrivateOwner p pb.1)↔qrlocalRecvA p t=qrlocalPrivateOwner p pb.1:=(AE).injective.eq_iff
      have be:BD (qrlocalRecvB p t)=BD pb.2↔qrlocalRecvB p t=pb.2:=(qrLocalCol_inj2039 L j).eq_iff
      simp [qrlocalCorr,qrPairCorrection2039,ambientCorrection,qrPairTargetEmbedding2039,
        qrPairTarget2039,qrPairPrivate_read2039,
        qrPairPrivate_ownerA2039,hxOS,hyOS,ae,be]
    · have ae:AE (qrlocalRecvA p t)=AE pa.val.2↔qrlocalRecvA p t=pa.val.2:=(AE).injective.eq_iff
      have be:BD (qrlocalRecvB p t)=BD ⟨0,(qrl_shape_gates p).2.2.1⟩↔(qrlocalRecvB p t).val=0:=
        (qrLocalCol_inj2039 L j).eq_iff.trans Fin.ext_iff
      simp [qrlocalCorr,qrPairCorrection2039,ambientCorrection,qrPairTargetEmbedding2039,
        qrPairTarget2039,qrPairPrivate_read2039,
        qrPairPrivate_ownerB2039,hxOS,hyOS,ae,be]
  let col:=augmentLocalColumn OS (qrPairFreeLabel2039 L hk hf i j) Tgt
    (qrPairRadLabel2039 L hk hf i j) (qrPairCorrection2039 L hk hf i j)
  let M:=ambientPhysicalMatrix X Y RX RY FC PC OA OB
  let Local:=augmentMatrix (qrlocalA p D) (qrlocalB p D) (qrlocalCorr p D)
  have read:∀v c,Local v c=M ((qrPairRowE2039 L hk hf i j) v).val (col c):=by
    rintro ⟨o,t⟩ c
    rw [qrPairRowE_read2039]
    exact local_augment_entry_read OS (qrPairFreeLabel2039 L hk hf i j) Tgt
      (qrPairRadLabel2039 L hk hf i j) (qrPairCorrection2039 L hk hf i j)
      (ambientFree X Y FC) (ambientRadial RX RY) (ambientCorrection X Y PC OA OB)
      (qrlocalA p D) (qrlocalB p D) (qrlocalCorr p D) aRead bRead cRead (o,t) c
  have sur:=ambient_slice_onto_of_local (qrRowTag2039 L) (i,j) M Local
    (qrPairRowE2039 L hk hf i j) col read onto
  refine ⟨x,?_⟩
  have mapEq:(qrAmbientPoly2039 L).map (eval x)=M:=
    ambientPhysicalMatrix_map (eval x) _ _ _ _ _ _ _ _
  have eq:((qrAmbientPoly2039 L).submatrix (fun z:TaggedRows (qrRowTag2039 L) (i,j)=>z.val) id).map (eval x)=
      ambientSlice (qrRowTag2039 L) M (i,j):=by
    ext z c
    exact congrArg (fun A=>A z.val c) mapEq
  rwa [eq]

theorem qrAllLocalIntoGlobalSlices2039
    (localWitness:∀i j:QRBlock k u,QRLocalWitness2039 (qrLayoutPairSpec2039 L hk hf i j)):
    ∀ij,QRLocalAmbientOffer2039 L ij := by
  rintro ⟨i,j⟩
  obtain ⟨D,hD⟩:=localWitness i j
  exact qrLocalIntoGlobalSlice2039 L hk hf i j D hD

#print axioms qrLocalIntoGlobalSlice2039
#print axioms qrAllLocalIntoGlobalSlices2039
end
end RectangularH3.FAOriginalQR2039
