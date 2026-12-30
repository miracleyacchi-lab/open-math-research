import FBV4LocalOriginalTemplateV5_2039
import QRLocalOriginalTemplate2039
namespace RectangularH3.FBOriginalV24
open FAOriginalQR2039 Matrix
open scoped BigOperators
noncomputable section

def v4QRShape (s:V4Block):QRBlockShape2039:=⟨s.width,s.height,s.marked⟩
def v4QRSpec (p:Fin 19):QRPairSpec2039 :=
  ⟨v4la p,6,v4QRShape (v4ls p),v4QRShape (v4lt p),v4lsame p,by decide,by
    have h:=v4l_shape_gates p
    refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2.1,?_⟩
    intro e
    exact congrArg v4QRShape (h.2.2.2.2.2.2.2 e)⟩
def v4ToQRFactors (p:Fin 19) (D:V4LocalFactors p):QRLocalFactors2039 (v4QRSpec p):=
  ⟨D.X,D.Y,D.RX,D.RY,D.sameX,D.sameY⟩

theorem v4QRFreeA_read (p:Fin 19) (u:LU p):
    qrlocalFreeA (v4QRSpec p) u=v4localFreeA p u:=by
  apply Fin.ext
  rfl
theorem v4QRFreeB_read (p:Fin 19) (u:LU p):
    qrlocalFreeB (v4QRSpec p) u=v4localFreeB p u:=by
  apply Fin.ext
  rfl
theorem v4QRRecvA_read (p:Fin 19) (j:LD p):
    qrlocalRecvA (v4QRSpec p) j=v4localRecvA p j:=by
  apply Fin.ext
  rfl
theorem v4QRRecvB_read (p:Fin 19) (j:LD p):
    qrlocalRecvB (v4QRSpec p) j=v4localRecvB p j:=by
  apply Fin.ext
  rfl
theorem v4QRPrivA_read (p:Fin 19) (x:LPrivate p):
    qrlocalPrivateA (v4QRSpec p) x=v4localPrivateA p x:=by
  rcases x with x|x <;> apply Fin.ext <;> rfl
theorem v4QRPrivB_read (p:Fin 19) (x:LPrivate p):
    qrlocalPrivateB (v4QRSpec p) x=v4localPrivateB p x:=by
  rcases x with x|x <;> apply Fin.ext <;> rfl
theorem v4QRPrivOwner_read (p:Fin 19) (x:LPrivate p):
    qrlocalPrivateOwner (v4QRSpec p) x=v4localPrivateOwner p x:=by
  rcases x with x|x <;> apply Fin.ext <;> rfl

def v4ToQRLabel (p:Fin 19):LCorr p→QRLCorr2039 (v4QRSpec p)
  | .inl ob=>.inl ob
  | .inr (.inl oa)=>.inr (.inl ⟨oa.val,oa.property⟩)
  | .inr (.inr (.inl pb))=>.inr (.inr (.inl pb))
  | .inr (.inr (.inr pa))=>.inr (.inr (.inr ⟨pa.val,by
      refine ⟨pa.property.1,?_⟩
      change (qrlocalPrivateOwner (v4QRSpec p) pa.val.1).val=qrlCp (v4QRSpec p)
      rw [v4QRPrivOwner_read]
      exact pa.property.2⟩))

theorem v4ToQR_aRead (p:Fin 19) (D:V4LocalFactors p):
    v4localA p D=qrlocalA (v4QRSpec p) (v4ToQRFactors p D):=by
  ext l u
  change D.X l (v4localFreeA p u)*D.Y l (v4localFreeB p u)=
    D.X l (qrlocalFreeA (v4QRSpec p) u)*D.Y l (qrlocalFreeB (v4QRSpec p) u)
  rw [v4QRFreeA_read,v4QRFreeB_read]

theorem v4ToQR_bRead (p:Fin 19) (D:V4LocalFactors p):
    v4localB p D=qrlocalB (v4QRSpec p) (v4ToQRFactors p D):=by
  classical
  ext l j
  by_cases h:l.val<v4lNr p
  · have hq:l.val<qrlNr (v4QRSpec p):=h
    have left:v4localB p D l j=D.RX ⟨l.val,h⟩ (v4localRecvA p j)*D.RY ⟨l.val,h⟩ (v4localRecvB p j):=by
      unfold v4localB
      exact dif_pos h
    have right:qrlocalB (v4QRSpec p) (v4ToQRFactors p D) l j=
        D.RX ⟨l.val,h⟩ (qrlocalRecvA (v4QRSpec p) j)*D.RY ⟨l.val,h⟩ (qrlocalRecvB (v4QRSpec p) j):=by
      unfold qrlocalB
      exact dif_pos hq
    rw [left,right,v4QRRecvA_read,v4QRRecvB_read]
  · have hq:¬l.val<qrlNr (v4QRSpec p):=h
    have left:v4localB p D l j=(if j.val=v4lCp p*(v4lt p).width then (1:ℂ) else 0):=by
      unfold v4localB
      exact dif_neg h
    have right:qrlocalB (v4QRSpec p) (v4ToQRFactors p D) l j=
        (if j.val=v4lCp p*(v4lt p).width then (1:ℂ) else 0):=by
      unfold qrlocalB
      exact dif_neg hq
    exact left.trans right.symm

theorem v4ToQR_cRead (p:Fin 19) (D:V4LocalFactors p) (h:LCorr p):
    v4localCorr p D h=qrlocalCorr (v4QRSpec p) (v4ToQRFactors p D) (v4ToQRLabel p h):=by
  classical
  ext l j
  rcases h with ⟨o,b⟩|h
  · change (if l=o then D.X o (v4localRecvA p j)*(if v4localRecvB p j=b then (1:ℂ) else 0) else 0)=
      (if l=o then D.X o (qrlocalRecvA (v4QRSpec p) j)*(if qrlocalRecvB (v4QRSpec p) j=b then (1:ℂ) else 0) else 0)
    simp only [v4QRRecvA_read,v4QRRecvB_read]
  · rcases h with ⟨⟨o,i⟩,hs⟩|h
    · have ew:(v4ls p).width=(v4lt p).width:=
        congrArg V4Block.width ((v4l_shape_gates p).2.2.2.2.2.2.2 hs)
      let b0:LBsrc p:=⟨(v4localRecvB p j).val,lt_of_lt_of_le (v4localRecvB p j).isLt (le_of_eq ew.symm)⟩
      let b1:LBsrc p:=⟨(qrlocalRecvB (v4QRSpec p) j).val,
        lt_of_lt_of_le (qrlocalRecvB (v4QRSpec p) j).isLt (le_of_eq ew.symm)⟩
      have eb:b1=b0:=Fin.ext (congrArg Fin.val (v4QRRecvB_read p j))
      change (if l=o then (if v4localRecvA p j=i then (1:ℂ) else 0)*D.Y o b0 else 0)=
        (if l=o then (if qrlocalRecvA (v4QRSpec p) j=i then (1:ℂ) else 0)*D.Y o b1 else 0)
      simp only [v4QRRecvA_read,eb]
    · rcases h with ⟨x,b⟩|⟨⟨x,i⟩,hp⟩
      · change D.X l (v4localPrivateA p x)*D.Y l (v4localPrivateB p x)*
          (if v4localRecvA p j=v4localPrivateOwner p x ∧ v4localRecvB p j=b then (1:ℂ) else 0)=
          D.X l (qrlocalPrivateA (v4QRSpec p) x)*D.Y l (qrlocalPrivateB (v4QRSpec p) x)*
          (if qrlocalRecvA (v4QRSpec p) j=qrlocalPrivateOwner (v4QRSpec p) x ∧ qrlocalRecvB (v4QRSpec p) j=b then (1:ℂ) else 0)
        simp only [v4QRPrivA_read,v4QRPrivB_read,v4QRPrivOwner_read,v4QRRecvA_read,v4QRRecvB_read]
      · change D.X l (v4localPrivateA p x)*D.Y l (v4localPrivateB p x)*
          (if v4localRecvA p j=i ∧ (v4localRecvB p j).val=0 then (1:ℂ) else 0)=
          D.X l (qrlocalPrivateA (v4QRSpec p) x)*D.Y l (qrlocalPrivateB (v4QRSpec p) x)*
          (if qrlocalRecvA (v4QRSpec p) j=i ∧ (qrlocalRecvB (v4QRSpec p) j).val=0 then (1:ℂ) else 0)
        simp only [v4QRPrivA_read,v4QRPrivB_read,v4QRRecvA_read,v4QRRecvB_read]

#print axioms v4QRSpec
#print axioms v4ToQRFactors
#print axioms v4QRFreeA_read
#print axioms v4QRFreeB_read
#print axioms v4QRRecvA_read
#print axioms v4QRRecvB_read
#print axioms v4QRPrivA_read
#print axioms v4QRPrivB_read
#print axioms v4QRPrivOwner_read
#print axioms v4ToQRLabel
#print axioms v4ToQR_aRead
#print axioms v4ToQR_bRead
#print axioms v4ToQR_cRead
end
end RectangularH3.FBOriginalV24
