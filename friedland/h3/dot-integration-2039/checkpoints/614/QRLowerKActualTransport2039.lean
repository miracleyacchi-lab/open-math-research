import QRLowerKPrivate2039
import FBLocalAmbientEmbeddingV3
namespace RectangularH3.FAOriginalQR2039
open Matrix RectangularH3.FBOriginalV24
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
abbrev QRAugCols2039 (p:QRPairSpec2039) := (QRLU2039 p×QRLD2039 p)⊕((QRLOsrc2039 p×QRLP2039 p)⊕QRLCorr2039 p)
section
variable (p:QRPairSpec2039)(k':ℕ)(hk':2≤k')(hle:k'≤qrlk p)
local notation "q" => qrLowerK p k' hk' hle
def qrLowerFactors (D:QRLocalFactors2039 p):QRLocalFactors2039 q := ⟨D.X,D.Y,D.RX,D.RY,D.sameX,D.sameY⟩
def qrLowerFree (u:QRLU2039 p):QRLU2039 q :=
  qrFreeAt q (qrlocalFreeA p u) (qrlocalFreeB p u)
    (by change k'≤qrlk p+u.val/((qrls p).width-(qrls p).marked); omega)
    (by change (qrls p).marked≤(qrls p).marked+u.val%((qrls p).width-(qrls p).marked); omega)
def qrLowerCol : QRAugCols2039 p→QRAugCols2039 q := by
  classical
  exact fun c=>match c with
  | .inl (u,d)=>.inl (qrLowerFree p k' hk' hle u,d)
  | .inr (.inl np)=>.inr (.inl np)
  | .inr (.inr (.inl ob))=>.inr (.inr (.inl ob))
  | .inr (.inr (.inr (.inl oa)))=>.inr (.inr (.inr (.inl oa)))
  | .inr (.inr (.inr (.inr (.inl pb))))=>
      if h:qrLowerKeep p k' pb.1 then
        .inr (.inr (.inr (.inr (.inl (qrKeepPrivate p k' hk' hle pb.1 h,pb.2)))))
      else .inl (qrFreeAt q (qrlocalPrivateA p pb.1) (qrlocalPrivateB p pb.1)
        (qrRemovedA p k' pb.1 h) (qrRemovedB p k' pb.1 h), qrRecvAt q (qrlocalPrivateOwner p pb.1) pb.2)
  | .inr (.inr (.inr (.inr (.inr pa))))=>.inr (.inr (.inr (.inr (.inr (qrLowerPA p k' hk' hle pa)))))

theorem qrLowerColRead (D:QRLocalFactors2039 p) (r:QRLOsrc2039 p×QRLD2039 p) (c:QRAugCols2039 p) :
    augmentMatrix (qrlocalA p D) (qrlocalB p D) (qrlocalCorr p D) r c =
    augmentMatrix (qrlocalA q (qrLowerFactors p k' hk' hle D))
      (qrlocalB q (qrLowerFactors p k' hk' hle D))
      (qrlocalCorr q (qrLowerFactors p k' hk' hle D)) r (qrLowerCol p k' hk' hle c) := by
  classical
  rcases r with ⟨l,j⟩
  rcases c with ud|(np|v)
  · rcases ud with ⟨u,d⟩
    simp [qrLowerCol,augmentMatrix,qrlocalA,qrLowerFree,qrFreeAt_A,qrFreeAt_B,qrLowerFactors]
  · rcases np with ⟨l0,r0⟩
    rfl
  · rcases v with ob|oa|pb|pa
    · rfl
    · rfl
    · by_cases h:qrLowerKeep p k' pb.1
      · simp [qrLowerCol,h,augmentMatrix,qrlocalCorr,qrLowerFactors,qrKeepA,qrKeepB,qrKeepOwner]
      · have eqv : j=qrRecvAt q (qrlocalPrivateOwner p pb.1) pb.2 ↔
            qrlocalRecvA p j=qrlocalPrivateOwner p pb.1 ∧ qrlocalRecvB p j=pb.2 :=
          qrRecvAt_eq_iff q j (qrlocalPrivateOwner p pb.1) pb.2
        by_cases e:qrlocalRecvA p j=qrlocalPrivateOwner p pb.1 ∧ qrlocalRecvB p j=pb.2
        · have he:=eqv.mpr e
          simp [qrLowerCol,h,augmentMatrix,qrlocalCorr,qrlocalA,qrLowerFactors,qrFreeAt_A,qrFreeAt_B,e,he]
        · have hn:j≠qrRecvAt q (qrlocalPrivateOwner p pb.1) pb.2:=fun he=>e (eqv.mp he)
          simp [qrLowerCol,h,augmentMatrix,qrlocalCorr,qrlocalA,qrLowerFactors,qrFreeAt_A,qrFreeAt_B,e,hn]
    · simp [qrLowerCol,augmentMatrix,qrlocalCorr,qrLowerFactors,qrLowerPA,qrKeepA,qrKeepB]

theorem qrLocalWitness_lowerK2039 (h:QRLocalWitness2039 p):QRLocalWitness2039 q := by
  classical
  obtain ⟨D,onto⟩:=h
  let D' := qrLowerFactors p k' hk' hle D
  refine ⟨D',?_⟩
  let R := QRLOsrc2039 p×QRLD2039 p
  let C := QRAugCols2039 q
  let M : Matrix R C ℂ := augmentMatrix (qrlocalA q D') (qrlocalB q D') (qrlocalCorr q D')
  let L : Matrix R (QRAugCols2039 p) ℂ := augmentMatrix (qrlocalA p D) (qrlocalB p D) (qrlocalCorr p D)
  let rowTag:R→Unit:=fun _=>()
  let colTag:C→Unit:=fun _=>()
  let row:R≃TaggedRows rowTag ():=⟨fun r=>⟨r,rfl⟩,Subtype.val,fun _=>rfl,fun r=>Subtype.ext rfl⟩
  have read:∀r c,L r c=M (row r).val (qrLowerCol p k' hk' hle c) := by
    intro r c
    exact qrLowerColRead p k' hk' hle D r c
  have hs:=ambient_slice_onto_of_local rowTag () M L row (qrLowerCol p k' hk' hle) read onto
  change Function.Surjective M.mulVec
  apply supported_ambient_from_slices rowTag colTag M
  · intro r c ne; exact False.elim (ne rfl)
  · rintro ⟨⟩; exact hs
end
#print axioms qrLowerColRead
#print axioms qrLocalWitness_lowerK2039
end
end RectangularH3.FAOriginalQR2039
