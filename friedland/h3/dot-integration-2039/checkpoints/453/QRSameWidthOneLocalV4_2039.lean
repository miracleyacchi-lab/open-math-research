import QRLocalPairBasicReadsV3_2039
import QRGroupedTargetSampleV4_2039

/- SAME unmarked physical block of width one. The actual ordinary A
   derivative column is the literal unit coordinate on every required
   local row. No projected inverse or general rank is assumed. The
   local pure-factor sample can be chosen nonzero; the common global
   radial rank is witnessed independently and imposed simultaneously. -/
namespace RectangularH3.FAOriginalQR2039
open Matrix RectangularH3.FBOriginalV24
noncomputable section

theorem qrSameWidthOneLocal2039 (p:QRPairSpec2039)
    (hs:qrlsame p=true) (hm:(qrlt p).width=1) :
    QRLocalWitness2039 p := by
  classical
  let D:QRLocalFactors2039 p:={
    X:=fun _ a=>if a.val=0 then 1 else 0
    Y:=fun _ _=>1
    RX:=fun _ a=>if a.val=0 then 1 else 0
    RY:=fun _ _=>1
    sameX:=fun _ _ _ _=>rfl
    sameY:=fun _ _ _ _ _ _ _=>rfl }
  let A0:=qrlocalA p D
  let B0:=qrlocalB p D
  let C:=qrlocalCorr p D
  let M:=augmentMatrix A0 B0 C
  let ch:(QRLOsrc2039 p×QRLD2039 p)→((QRLU2039 p×QRLD2039 p)⊕
      ((QRLOsrc2039 p×QRLP2039 p)⊕QRLCorr2039 p)):=
    fun z=>.inr (.inr (.inr (.inl ⟨(z.1,qrlocalRecvA p z.2),hs⟩)))
  refine ⟨D,qrOntoOfUnitColumns2039 M ch ?_⟩
  rintro ⟨o,t⟩ ⟨o',t'⟩
  have ae:qrlocalRecvA p t'=qrlocalRecvA p t ↔ t'=t:=by
    constructor
    · intro h
      apply qrLocalRecv_inj2039 p
      have eB:qrlocalRecvB p t'=qrlocalRecvB p t:=by
        have h1 : (qrlocalRecvB p t').val < 1 := lt_of_lt_of_le (qrlocalRecvB p t').isLt (le_of_eq hm)
        have h2 : (qrlocalRecvB p t).val < 1 := lt_of_lt_of_le (qrlocalRecvB p t).isLt (le_of_eq hm)
        exact Fin.ext (by omega)
      exact Prod.ext h eB
    · intro h; exact congrArg (qrlocalRecvA p) h
  change (if o'=o then (if qrlocalRecvA p t'=qrlocalRecvA p t then (1:ℂ) else 0)*1 else 0)=_
  by_cases ho:o'=o
  · by_cases ht:t'=t
    · have ha:=ae.mpr ht
      have hp:(o',t')=(o,t):=Prod.ext ho ht
      simp only [if_pos ho,if_pos ha,if_pos hp,mul_one]
    · have ha:qrlocalRecvA p t'≠qrlocalRecvA p t:=fun e=>ht (ae.mp e)
      have hp:(o',t')≠(o,t):=fun e=>ht (congrArg Prod.snd e)
      simp only [if_pos ho,if_neg ha,if_neg hp,mul_one]
  · have hp:(o',t')≠(o,t):=fun e=>ho (congrArg Prod.fst e)
    simp only [if_neg ho,if_neg hp]

#print axioms qrSameWidthOneLocal2039
end
end RectangularH3.FAOriginalQR2039
