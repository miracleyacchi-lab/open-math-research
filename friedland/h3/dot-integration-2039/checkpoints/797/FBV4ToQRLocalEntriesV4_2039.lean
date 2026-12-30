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
  · have lab:v4ToQRLabel p (.inl (o,b))=(.inl (o,b):QRLCorr2039 (v4QRSpec p)):=rfl
    rw [lab]
    by_cases ho:l=o
    · by_cases hb:v4localRecvB p j=b
      · have hbq:qrlocalRecvB (v4QRSpec p) j=b:=(v4QRRecvB_read p j).trans hb
        have left:v4localCorr p D (.inl (o,b)) l j=D.X o (v4localRecvA p j):=by
          simp only [v4localCorr,if_pos ho,if_pos hb,mul_one]
        have right:qrlocalCorr (v4QRSpec p) (v4ToQRFactors p D) (.inl (o,b)) l j=
            D.X o (qrlocalRecvA (v4QRSpec p) j):=by
          simp only [qrlocalCorr,if_pos hbq,mul_one]
          have hoq : (show QRLOsrc2039 (v4QRSpec p) from l) = (show QRLOsrc2039 (v4QRSpec p) from o) := ho
          split
          · rfl
          · rename_i hn
            exact False.elim (hn hoq)
        exact left.trans ((congrArg (D.X o) (v4QRRecvA_read p j).symm).trans right.symm)
      · have hbq:qrlocalRecvB (v4QRSpec p) j≠b:=fun h=>hb ((v4QRRecvB_read p j).symm.trans h)
        have left:v4localCorr p D (.inl (o,b)) l j=0:=by
          simp only [v4localCorr,if_pos ho,if_neg hb,mul_zero]
        have right:qrlocalCorr (v4QRSpec p) (v4ToQRFactors p D) (.inl (o,b)) l j=0:=by
          simp only [qrlocalCorr,if_neg hbq,mul_zero]
          split
          · rfl
          · rfl
        exact left.trans right.symm
    · have left:v4localCorr p D (.inl (o,b)) l j=0:=by
        simp only [v4localCorr,if_neg ho]
      have right:qrlocalCorr (v4QRSpec p) (v4ToQRFactors p D) (.inl (o,b)) l j=0:=by
        simp only [qrlocalCorr]
        have hoq : (show QRLOsrc2039 (v4QRSpec p) from l) ≠ (show QRLOsrc2039 (v4QRSpec p) from o) := ho
        split
        · rename_i he
          exact False.elim (hoq he)
        · rfl
      exact left.trans right.symm
  · rcases h with ⟨⟨o,i⟩,hs⟩|h
    · have lab:v4ToQRLabel p (.inr (.inl ⟨(o,i),hs⟩))=
          (.inr (.inl ⟨(o,i),hs⟩):QRLCorr2039 (v4QRSpec p)):=rfl
      rw [lab]
      have ew:(v4ls p).width=(v4lt p).width:=
        congrArg V4Block.width ((v4l_shape_gates p).2.2.2.2.2.2.2 hs)
      let b0:LBsrc p:=⟨(v4localRecvB p j).val,
        lt_of_lt_of_le (v4localRecvB p j).isLt (le_of_eq ew.symm)⟩
      let b1:LBsrc p:=⟨(qrlocalRecvB (v4QRSpec p) j).val,
        lt_of_lt_of_le (qrlocalRecvB (v4QRSpec p) j).isLt (le_of_eq ew.symm)⟩
      have eb:b1=b0:=by
        apply Fin.ext
        change (qrlocalRecvB (v4QRSpec p) j).val=(v4localRecvB p j).val
        exact congrArg Fin.val (v4QRRecvB_read p j)
      by_cases ho:l=o
      · by_cases ha:v4localRecvA p j=i
        · have haq:qrlocalRecvA (v4QRSpec p) j=i:=(v4QRRecvA_read p j).trans ha
          have left:v4localCorr p D (.inr (.inl ⟨(o,i),hs⟩)) l j=D.Y o b0:=by
            simp only [v4localCorr,if_pos ho,if_pos ha,one_mul]
            exact congrArg (D.Y o) (Fin.ext rfl)
          have right:qrlocalCorr (v4QRSpec p) (v4ToQRFactors p D)
              (.inr (.inl ⟨(o,i),hs⟩)) l j=D.Y o b1:=by
            simp only [qrlocalCorr,if_pos haq,one_mul]
            have hoq : (show QRLOsrc2039 (v4QRSpec p) from l) = (show QRLOsrc2039 (v4QRSpec p) from o) := ho
            split
            · exact congrArg (D.Y o) (Fin.ext rfl)
            · rename_i hn
              exact False.elim (hn hoq)
          exact left.trans ((congrArg (D.Y o) eb.symm).trans right.symm)
        · have haq:qrlocalRecvA (v4QRSpec p) j≠i:=fun h=>ha ((v4QRRecvA_read p j).symm.trans h)
          have left:v4localCorr p D (.inr (.inl ⟨(o,i),hs⟩)) l j=0:=by
            simp only [v4localCorr,if_pos ho,if_neg ha,zero_mul]
          have right:qrlocalCorr (v4QRSpec p) (v4ToQRFactors p D)
              (.inr (.inl ⟨(o,i),hs⟩)) l j=0:=by
            simp only [qrlocalCorr,if_neg haq,zero_mul]
            split
            · rfl
            · rfl
          exact left.trans right.symm
      · have left:v4localCorr p D (.inr (.inl ⟨(o,i),hs⟩)) l j=0:=by
          simp only [v4localCorr,if_neg ho]
        have right:qrlocalCorr (v4QRSpec p) (v4ToQRFactors p D)
            (.inr (.inl ⟨(o,i),hs⟩)) l j=0:=by
          simp only [qrlocalCorr]
          have hoq : (show QRLOsrc2039 (v4QRSpec p) from l) ≠ (show QRLOsrc2039 (v4QRSpec p) from o) := ho
          split
          · rename_i he
            exact False.elim (hoq he)
          · rfl
        exact left.trans right.symm
    · rcases h with ⟨x,b⟩|⟨⟨x,i⟩,hp⟩
      · have lab:v4ToQRLabel p (.inr (.inr (.inl (x,b))))=
            (.inr (.inr (.inl (x,b))):QRLCorr2039 (v4QRSpec p)):=rfl
        rw [lab]
        have iff:(qrlocalRecvA (v4QRSpec p) j=qrlocalPrivateOwner (v4QRSpec p) x ∧
            qrlocalRecvB (v4QRSpec p) j=b) ↔
            (v4localRecvA p j=v4localPrivateOwner p x ∧ v4localRecvB p j=b):=by
          constructor
          · rintro ⟨ha,hb⟩
            exact ⟨(v4QRRecvA_read p j).symm.trans (ha.trans (v4QRPrivOwner_read p x)), (v4QRRecvB_read p j).symm.trans hb⟩
          · rintro ⟨ha,hb⟩
            exact ⟨(v4QRRecvA_read p j).trans (ha.trans (v4QRPrivOwner_read p x).symm), (v4QRRecvB_read p j).trans hb⟩
        by_cases he:v4localRecvA p j=v4localPrivateOwner p x ∧ v4localRecvB p j=b
        · have heq:=iff.mpr he
          have left:v4localCorr p D (.inr (.inr (.inl (x,b)))) l j=
              D.X l (v4localPrivateA p x)*D.Y l (v4localPrivateB p x):=by
            simp only [v4localCorr,if_pos he,mul_one]
          have right:qrlocalCorr (v4QRSpec p) (v4ToQRFactors p D)
              (.inr (.inr (.inl (x,b)))) l j=
              D.X l (qrlocalPrivateA (v4QRSpec p) x)*D.Y l (qrlocalPrivateB (v4QRSpec p) x):=by
            simp only [qrlocalCorr,if_pos heq,mul_one]
            rfl
          have e:D.X l (v4localPrivateA p x)*D.Y l (v4localPrivateB p x)=
              D.X l (qrlocalPrivateA (v4QRSpec p) x)*D.Y l (qrlocalPrivateB (v4QRSpec p) x):=by
            rw [v4QRPrivA_read,v4QRPrivB_read]
          exact left.trans (e.trans right.symm)
        · have heq:¬(qrlocalRecvA (v4QRSpec p) j=qrlocalPrivateOwner (v4QRSpec p) x ∧
              qrlocalRecvB (v4QRSpec p) j=b):=fun h=>he (iff.mp h)
          have left:v4localCorr p D (.inr (.inr (.inl (x,b)))) l j=0:=by
            simp only [v4localCorr,if_neg he,mul_zero]
          have right:qrlocalCorr (v4QRSpec p) (v4ToQRFactors p D)
              (.inr (.inr (.inl (x,b)))) l j=0:=by
            simp only [qrlocalCorr,if_neg heq,mul_zero]
          exact left.trans right.symm
      · let qa:QRLPrivA2039 (v4QRSpec p):=⟨(x,i),by
          refine ⟨hp.1,?_⟩
          change (qrlocalPrivateOwner (v4QRSpec p) x).val=qrlCp (v4QRSpec p)
          rw [v4QRPrivOwner_read]
          exact hp.2⟩
        have lab:v4ToQRLabel p (.inr (.inr (.inr ⟨(x,i),hp⟩)))=
            (.inr (.inr (.inr qa)):QRLCorr2039 (v4QRSpec p)):=rfl
        rw [lab]
        have iff:(qrlocalRecvA (v4QRSpec p) j=i ∧ (qrlocalRecvB (v4QRSpec p) j).val=0) ↔
            (v4localRecvA p j=i ∧ (v4localRecvB p j).val=0):=by
          have hB : (qrlocalRecvB (v4QRSpec p) j).val = (v4localRecvB p j).val :=
            congrArg Fin.val (v4QRRecvB_read p j)
          constructor
          · rintro ⟨ha,hb⟩
            exact ⟨(v4QRRecvA_read p j).symm.trans ha,hB.symm.trans hb⟩
          · rintro ⟨ha,hb⟩
            exact ⟨(v4QRRecvA_read p j).trans ha,hB.trans hb⟩
        by_cases he:v4localRecvA p j=i ∧ (v4localRecvB p j).val=0
        · have heq:=iff.mpr he
          have left:v4localCorr p D (.inr (.inr (.inr ⟨(x,i),hp⟩))) l j=
              D.X l (v4localPrivateA p x)*D.Y l (v4localPrivateB p x):=by
            simp only [v4localCorr,if_pos he,mul_one]
          have right:qrlocalCorr (v4QRSpec p) (v4ToQRFactors p D)
              (.inr (.inr (.inr qa))) l j=
              D.X l (qrlocalPrivateA (v4QRSpec p) x)*D.Y l (qrlocalPrivateB (v4QRSpec p) x):=by
            simp only [qrlocalCorr]
            have heq' : qrlocalRecvA (v4QRSpec p) j=qa.val.2 ∧ (qrlocalRecvB (v4QRSpec p) j).val=0 := heq
            split
            · exact (mul_one _).trans (by rfl)
            · rename_i hn
              exact False.elim (hn heq')
          have e:D.X l (v4localPrivateA p x)*D.Y l (v4localPrivateB p x)=
              D.X l (qrlocalPrivateA (v4QRSpec p) x)*D.Y l (qrlocalPrivateB (v4QRSpec p) x):=by
            rw [v4QRPrivA_read,v4QRPrivB_read]
          exact left.trans (e.trans right.symm)
        · have heq:¬(qrlocalRecvA (v4QRSpec p) j=i ∧ (qrlocalRecvB (v4QRSpec p) j).val=0):=
            fun h=>he (iff.mp h)
          have left:v4localCorr p D (.inr (.inr (.inr ⟨(x,i),hp⟩))) l j=0:=by
            simp only [v4localCorr,if_neg he,mul_zero]
          have right:qrlocalCorr (v4QRSpec p) (v4ToQRFactors p D)
              (.inr (.inr (.inr qa))) l j=0:=by
            simp only [qrlocalCorr]
            have heq' : ¬(qrlocalRecvA (v4QRSpec p) j=qa.val.2 ∧ (qrlocalRecvB (v4QRSpec p) j).val=0) := heq
            split
            · rename_i he'
              exact False.elim (heq' he')
            · exact mul_zero _
          exact left.trans right.symm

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
