import QRSameWholeRowFactors2039
import FBV4SubfamilyIntoFullLocal
namespace RectangularH3.FAOriginalQR2039
open Matrix RectangularH3.FBOriginalV24
open scoped BigOperators
noncomputable section
variable (p:QRPairSpec2039)
local notation "A" => QRLA2039 p
local notation "Bt" => QRLBdst2039 p
local notation "U" => QRLU2039 p
local notation "G" => Fin (qrlNo p-qrlU p)
local notation "N" => QRLOsrc2039 p
abbrev QRWholeH2039 (p:QRPairSpec2039) := (Fin(qrlNo p-qrlU p)×QRLA2039 p)⊕(Fin(qrlNo p-qrlU p)×QRLA2039 p×{b:QRLBdst2039 p//0<b.val})
local notation "H" => QRWholeH2039 p
local notation "D0" => A×Bt
def qrWholeCorr (hs:qrlsame p=true) (hm:(qrls p).marked=1) (hD:qrlNo p-qrlU p≤qrla p-qrlk p):H→Matrix (U⊕G) D0 ℂ
  | .inl (g,i),o,d=>if o=.inr g ∧ d.1=i then 1 else 0
  | .inr (g,i,b),o,d=>if o=.inl (qrWholeFree p hs hm hD g b) ∧ d.1=i ∧ d.2=b.val then 1 else 0
def qrWholeCorrMap (hs:qrlsame p=true) (hm:(qrls p).marked=1) (hD:qrlNo p-qrlU p≤qrla p-qrlk p) (oe:U⊕G≃N):H→QRLCorr2039 p
  | .inl (g,i)=>.inr (.inl ⟨(oe (.inr g),i),hs⟩)
  | .inr (g,i,b)=>.inr (.inl ⟨(oe (.inl (qrWholeFree p hs hm hD g b)),i),hs⟩)
theorem qrWholeCorrRead (hs:qrlsame p=true) (hm:(qrls p).marked=1) (hD:qrlNo p-qrlU p≤qrla p-qrlk p) (oe:U⊕G≃N) (h:H) (o:U⊕G) (d:D0):
    qrWholeCorr p hs hm hD h o d=qrlocalCorr p (qrWholeFactors p hs hD oe) (qrWholeCorrMap p hs hm hD oe h) (oe o) ((qrLocalRecvE2039 p).symm d) := by
  classical
  have ea:=congrArg Prod.fst (qrLocalRecvE_read2039 p d)
  have eb:=congrArg Prod.snd (qrLocalRecvE_read2039 p d)
  rcases h with ⟨g,i⟩|⟨g,i,b⟩
  · by_cases e:o=Sum.inr g
    · subst o; simp [qrWholeCorr,qrWholeCorrMap,qrlocalCorr,qrWholeFactors,qrWholeY,ea]
    · have ne:oe o≠oe (Sum.inr g):=fun h=>e (oe.injective h)
      simp [qrWholeCorr,qrWholeCorrMap,qrlocalCorr,qrWholeFactors,e,ne]
  · let u:=qrWholeFree p hs hm hD g b
    by_cases e:o=Sum.inl u
    · subst o
      have eqb:qrWholeDstB p hs d.2=qrlocalFreeB p u ↔ d.2=b.val:=by
        rw [Fin.ext_iff,Fin.ext_iff]
        change d.2.val=(qrlocalFreeB p u).val ↔ d.2.val=b.val.val
        rw [qrWholeFreeB]
      simp only [qrWholeCorr,qrWholeCorrMap,qrlocalCorr,qrWholeFactors,Equiv.symm_apply_apply,qrWholeY,if_pos rfl,true_and]
      change (if d.1=i ∧ d.2=b.val then (1:ℂ) else 0)=
          (if qrlocalRecvA p ((qrLocalRecvE2039 p).symm d)=i then 1 else 0)*
          (if qrWholeDstB p hs (qrlocalRecvB p ((qrLocalRecvE2039 p).symm d))=qrlocalFreeB p u then 1 else 0)
      rw [ea,eb,eqb]
      by_cases hA:d.1=i <;> by_cases hB:d.2=b.val <;> simp [hA,hB]
    · have ne:oe o≠oe (Sum.inl u):=fun h=>e (oe.injective h)
      simp [qrWholeCorr,qrWholeCorrMap,qrlocalCorr,qrWholeFactors,e,ne,u]
#print axioms qrWholeCorrRead
end
end RectangularH3.FAOriginalQR2039
