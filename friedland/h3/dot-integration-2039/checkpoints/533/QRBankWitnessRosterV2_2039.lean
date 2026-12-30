import QRLiteralLayoutDispatchV3_2039
import QRLayoutOrbitOfferV4_2039

/- Only actually accepted QRLocalWitness objects may enter this roster.
   Each entry includes its true raw shape/mark/same key, exact shape
   proof, and actual local interpolation statement. A list membership
   transports a genuine witness by exact key equality, never old rank
   integers. This is the final source-level layout/bank orbit bridge. -/
namespace RectangularH3.FAOriginalQR2039
open RectangularH3.PaperPencil
noncomputable section

structure QRBankWitness2039 where
  key : QRRawPairKey2039
  valid : key.valid
  witness : QRLocalWitness2039 (key.spec valid)

def qrBankOfLocal2039 (p:QRPairSpec2039) (h:QRLocalWitness2039 p):QRBankWitness2039 where
  key:=p.raw
  valid:=⟨p.hk,p.gate⟩
  witness:=by
    have eq:p.raw.spec ⟨p.hk,p.gate⟩=p:=QRPairSpec2039.raw_inj (QRRawPairKey2039.spec_raw _ _)
    rw [eq]
    exact h

def qrBankKeys2039 (entries:List QRBankWitness2039):List QRRawPairKey2039:=
  entries.map QRBankWitness2039.key

theorem qrBankKeysSound2039 (entries:List QRBankWitness2039):
    ∀p,p∈qrBankKeys2039 entries→∃h:p.valid,QRLocalWitness2039 (p.spec h) := by
  intro p hp
  obtain ⟨entry,_,eq⟩:=List.mem_map.mp hp
  subst p
  exact ⟨entry.valid,entry.witness⟩

theorem qrLayoutOrbitOfBank2039 {a b c r k u:ℕ}
    (L:QRLayout2039 a b r k u) (hk:2≤k) (hf:∀i,0<L.width i-qrMarked2039 i)
    (hr:r≤a*b) (entries:List QRBankWitness2039)
    (cover:∀i j,qrLayoutPairKey2039 L i j∈qrBankKeys2039 entries):
    ∃mark:Fin k↪Fin r,QROriginalOrbitSeed2039 (a:=a) (b:=b) (c:=c)
      (R:=Fin (a-k)) (B:=Fin (b-k)) mark :=
  qrLayoutOrbitOffer2039 L hk hf hr
    (qrLayoutDispatchLocal2039 L hk hf (qrBankKeys2039 entries) cover (qrBankKeysSound2039 entries))

#print axioms qrBankOfLocal2039
#print axioms qrBankKeysSound2039
#print axioms qrLayoutOrbitOfBank2039
end
end RectangularH3.FAOriginalQR2039
