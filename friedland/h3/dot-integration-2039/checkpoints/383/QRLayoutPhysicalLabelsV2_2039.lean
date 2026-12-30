import QRLayoutPairCoordinatesV2_2039
import QRLocalPairBasicReadsV2_2039
import QRGlobalLayoutAmbientV2_2039

/- Generic physical label transport for a true ordered pair in any QR
   block layout. Standardized source/receiver marks become their actual
   original owners; all global columns are from the original allowed
   Cartesian free/private/radial/ordinary direction families. -/
namespace RectangularH3.FAOriginalQR2039
open Matrix MvPolynomial RectangularH3.FBOriginalV24
noncomputable section
variable {a b r k u:ℕ} (L:QRLayout2039 a b r k u)
variable (hk:2≤k) (hf:∀i,0<L.width i-qrMarked2039 i) (i j:QRBlock k u)
local notation "p" => qrLayoutPairSpec2039 L hk hf i j
local notation "AX" => qrAxisAE2039 L
local notation "BX" => qrAxisBE2039 L
local notation "AE" => qrLayoutPairAE2039 L hk i j
local notation "BS" => qrLocalCol2039 L i
local notation "BD" => qrLocalCol2039 L j
local notation "O" => qrOrdLabels2039 L
local notation "R" => Fin (a-k)
local notation "BF" => Fin (b-k)
local notation "M" => Fin k
local notation "GP" => PhysicalPrivate M R BF

abbrev qrPairSrcOrdE2039 : QRLOsrc2039 p≃BlockOrdinary (qrBlockO2039 L) i:=
  qrLocalOrdE2039 L i
abbrev qrPairDstOrdE2039 : QRLOdst2039 p≃BlockOrdinary (qrBlockO2039 L) j:=
  qrLocalOrdE2039 L j

def qrPairSrcOrd2039 (o:QRLOsrc2039 p):O:=
  (qrPairSrcOrdE2039 L hk hf i j o).val
def qrPairDstOrd2039 (o:QRLOdst2039 p):O:=
  (qrPairDstOrdE2039 L hk hf i j o).val

abbrev qrPairSrcBE2039 : QRLBsrc2039 p≃BlockColumn (qrBlockB2039 L) i:=
  qrLocalColE2039 L i
abbrev qrPairDstBE2039 : QRLBdst2039 p≃BlockColumn (qrBlockB2039 L) j:=
  qrLocalColE2039 L j

theorem qrPairActualOrd_src2039 (o:QRLOsrc2039 p):qrBlockO2039 L (qrPairSrcOrd2039 L hk hf i j o)=i:=
  (qrPairSrcOrdE2039 L hk hf i j o).property

theorem qrPairActualOrd_dst2039 (o:QRLOdst2039 p):qrBlockO2039 L (qrPairDstOrd2039 L hk hf i j o)=j:=
  (qrPairDstOrdE2039 L hk hf i j o).property

def qrPairFreeTail2039 (v:QRLU2039 p):R :=
  ⟨(qrlocalFreeA p v).val-k,by
    have h:=(qrlocalFreeA p v).isLt
    change k+v.val/(L.width i-qrMarked2039 i)-k<a-k
    change k+v.val/(L.width i-qrMarked2039 i)<a at h
    omega⟩

def qrPairFreeLabel2039 (v:QRLU2039 p):R×BF:=
  (qrPairFreeTail2039 L hk hf i j v,
   qrLayoutFreeBLabel2039 L i (qrlocalFreeB p v) (by simp [qrlocalFreeB,qrLayoutPairSpec2039,qrBlockShape2039,qrls]))

theorem qrPairFreeLabel_read2039 (v:QRLU2039 p):
    physicalFreeCell AX BX (qrPairFreeLabel2039 L hk hf i j v)=
      (AE (qrlocalFreeA p v),BS (qrlocalFreeB p v)):=by
  have ha:qrlocalFreeA p v=qrStandardAE2039 L (.inr (qrPairFreeTail2039 L hk hf i j v)):=by
    apply Fin.ext
    rw [qrStandardA_tail2039]
    change k+v.val/(L.width i-qrMarked2039 i)=k+(k+v.val/(L.width i-qrMarked2039 i)-k)
    omega
  rw [ha,qrPairAE_tail2039]
  exact Prod.ext rfl (qrLayoutFreeBLabel_read2039 L i _ _)

theorem qrPairPrivateMarked2039 (v:Fin (a-k)×Fin (qrMarked2039 i)):
    qrMarked2039 i=1:=by
  cases i with
  | inl h=>rfl
  | inr h=>have ht:=v.2.isLt;simp [qrMarked2039] at ht

def qrPairPrivateLabel2039 (v:QRLPrivate2039 p):GP:=
  match v with
  | .inl q=>.inl (qrPairMarkPerm2039 hk i j q.1,
      qrLayoutFreeBLabel2039 L i (qrlocalPrivateB p (.inl q)) (by
        simp [qrlocalPrivateB,qrLayoutPairSpec2039,qrBlockShape2039,qrls]))
  | .inr q=>.inr (q.1,qrBlockMarkOf2039 i (qrPairPrivateMarked2039 (a:=a) (k:=k) (u:=u) (i:=i) q))

theorem qrPairPrivate_read2039 (v:QRLPrivate2039 p):
    physicalPrivateCell AX BX (qrPairPrivateLabel2039 L hk hf i j v)=
      (AE (qrlocalPrivateA p v),BS (qrlocalPrivateB p v)):=by
  rcases v with v|v
  · have ha:qrlocalPrivateA p (.inl v)=qrStandardAE2039 L (.inl v.1):=by
      apply Fin.ext
      rw [qrStandardA_mark2039]
      rfl
    rw [ha,qrPairAE_mark2039]
    exact Prod.ext rfl (qrLayoutFreeBLabel_read2039 L i _ _)
  · have ha:qrlocalPrivateA p (.inr v)=qrStandardAE2039 L (.inr v.1):=by
      apply Fin.ext
      rw [qrStandardA_tail2039]
      rfl
    rw [ha,qrPairAE_tail2039]
    have hb:(qrlocalPrivateB p (.inr v)).val=0:=by
      have hm:=qrPairPrivateMarked2039 (a:=a) (k:=k) (u:=u) (i:=i) v
      have ht:=v.2.isLt
      change v.2.val<qrMarked2039 i at ht
      change v.2.val=0
      omega
    rw [qrLayoutMarkB_read2039 L i (qrPairPrivateMarked2039 (a:=a) (k:=k) (u:=u) (i:=i) v) _ hb]
    rfl

theorem qrPairPrivate_ownerA2039 (v:QRLPrivate2039 p):
    qrOwnerA2039 L (qrPairPrivateLabel2039 L hk hf i j v)=AE (qrlocalPrivateOwner p v):=by
  rcases v with v|v
  · have ha:qrlocalPrivateOwner p (.inl v)=qrStandardAE2039 L (.inl v.1):=by
      apply Fin.ext
      rw [qrStandardA_mark2039]
      rfl
    rw [ha,qrPairAE_mark2039]
    rfl
  · have ha:qrlocalPrivateOwner p (.inr v)=qrStandardAE2039 L (.inl (qrMarkZero2039 hk)):=by
      apply Fin.ext
      rw [qrStandardA_mark2039]
      rfl
    rw [ha,qrPairSourceMarkA2039 L hk i j (qrPairPrivateMarked2039 (a:=a) (k:=k) (u:=u) (i:=i) v)]
    rfl


theorem qrPairTargetMarkedA2039 (h:qrMarked2039 j=1):
    AE ⟨qrlCp p,(qrl_shape_gates p).2.2.2.2.2.2.1⟩=
      AX (.inl (qrBlockMarkOf2039 j h)):=by
  have e:(⟨qrlCp p,(qrl_shape_gates p).2.2.2.2.2.2.1⟩:QRLA2039 p)=
      qrStandardAE2039 L (.inl (if i=j then qrMarkZero2039 hk else qrMarkOne2039 hk)):=by
    apply Fin.ext
    rw [qrStandardA_mark2039]
    by_cases h:i=j <;> simp [qrlCp,qrlsame,qrLayoutPairSpec2039,qrMarkZero2039,qrMarkOne2039,h]
  rw [e,qrPairTargetMarkA2039 L hk i j h]

theorem qrPairPrivate_ownerB2039 (v:QRLPrivA2039 p):
    qrOwnerB2039 L (qrPairPrivateLabel2039 L hk hf i j v.val.1)=
      BD ⟨0,(qrl_shape_gates p).2.2.1⟩:=by
  have hm:qrMarked2039 j=1:=v.property.1
  have eq:qrlocalPrivateOwner p v.val.1=⟨qrlCp p,(qrl_shape_gates p).2.2.2.2.2.2.1⟩:=
    Fin.ext v.property.2
  have hA:=qrPairPrivate_ownerA2039 L hk hf i j v.val.1
  rw [eq,qrPairTargetMarkedA2039 L hk hf i j hm] at hA
  have howner:physicalPrivateOwner (qrPairPrivateLabel2039 L hk hf i j v.val.1)=qrBlockMarkOf2039 j hm:=by
    change AX (.inl (physicalPrivateOwner (qrPairPrivateLabel2039 L hk hf i j v.val.1)))=
      AX (.inl (qrBlockMarkOf2039 j hm)) at hA
    exact Sum.inl.inj (AX.injective hA)
  rw [qrLayoutMarkB_read2039 L j hm _ rfl]
  change BX (.inl (physicalPrivateOwner (qrPairPrivateLabel2039 L hk hf i j v.val.1)))=_
  rw [howner]

def qrPairRadLabel2039 (l:QRLP2039 p):Fin r :=
  if h:l.val<qrlNr p then qrTagE2039 L (.inr (qrPairDstOrd2039 L hk hf i j ⟨l.val,h⟩))
  else qrTagE2039 L (.inl (qrBlockMarkOf2039 j (by
    have ht:=l.isLt
    have h1:=(qrl_shape_gates p).2.2.2.2.1
    change qrMarked2039 j≤1 at h1
    change l.val<qrlNr p+qrMarked2039 j at ht
    omega)))

def qrPairCorrection2039 (v:QRLCorr2039 p):AmbientDirection O (Fin a) (Fin b) GP :=
  match v with
  | .inl ob=>.inl (qrPairSrcOrd2039 L hk hf i j ob.1,BD ob.2)
  | .inr (.inl oa)=>.inr (.inl (qrPairSrcOrd2039 L hk hf i j oa.val.1,AE oa.val.2))
  | .inr (.inr (.inl pb))=>.inr (.inr (.inl (qrPairPrivateLabel2039 L hk hf i j pb.1,BD pb.2)))
  | .inr (.inr (.inr pa))=>.inr (.inr (.inr (qrPairPrivateLabel2039 L hk hf i j pa.val.1,AE pa.val.2)))

#print axioms qrPairFreeLabel_read2039
#print axioms qrPairPrivate_read2039
#print axioms qrPairPrivate_ownerA2039
#print axioms qrPairPrivate_ownerB2039
#print axioms qrPairRadLabel2039
#print axioms qrPairCorrection2039
end
end RectangularH3.FAOriginalQR2039
