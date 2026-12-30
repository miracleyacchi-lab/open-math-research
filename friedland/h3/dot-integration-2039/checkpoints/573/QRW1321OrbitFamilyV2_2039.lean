import QRFixedKey14PackedLocalWitnessV4_2039
import QRRegularLayoutDataV2_2039
import QRBankWitnessRosterV2_2039
import QRSameWidthOneLocalV4_2039
import QRFixedKey00LocalWitnessV2_2039
import QRFixedKey02GenericV2_2039
import QRFixedKey06GenericV2_2039
import QRFixedKey07GenericV2_2039
import QRFixedKey12GenericV2_2039
namespace RectangularH3.FAOriginalQR2039.W1321Family2039
open RectangularH3.PaperPencil
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
def shapes : QRRegularShapes2039 := ⟨3,14,1,2,1,3⟩
abbrev p01 : QRPairSpec2039 := ⟨13,5,⟨1,2,0⟩,⟨1,2,0⟩,true,by decide +kernel,by decide +kernel⟩
abbrev p08 : QRPairSpec2039 := ⟨13,5,⟨1,3,0⟩,⟨1,3,0⟩,true,by decide +kernel,by decide +kernel⟩
abbrev p03 : QRPairSpec2039 := ⟨13,5,⟨1,2,0⟩,⟨3,14,1⟩,false,by decide +kernel,by decide +kernel⟩
abbrev p09 : QRPairSpec2039 := ⟨13,5,⟨1,3,0⟩,⟨3,14,1⟩,false,by decide +kernel,by decide +kernel⟩
abbrev p13 : QRPairSpec2039 := ⟨13,5,⟨3,14,1⟩,⟨1,3,0⟩,false,by decide +kernel,by decide +kernel⟩
abbrev p14 : QRPairSpec2039 := ⟨13,5,⟨3,14,1⟩,⟨3,14,1⟩,false,by decide +kernel,by decide +kernel⟩
abbrev p15 : QRPairSpec2039 := ⟨13,5,⟨3,14,1⟩,⟨3,14,1⟩,true,by decide +kernel,by decide +kernel⟩
structure Pending2039 : Prop where
  local03 : QRLocalWitness2039 p03
  local09 : QRLocalWitness2039 p09
  local13 : QRLocalWitness2039 p13
  local15 : QRLocalWitness2039 p15
def entries (h:Pending2039) : List QRBankWitness2039 := [
  qrBankOfLocal2039 FixedKey00.p FixedKey00.localWitness,
  qrBankOfLocal2039 p01 (qrSameWidthOneLocal2039 p01 rfl rfl),
  qrBankOfLocal2039 FixedKey02.p FixedKey02.localWitness,
  qrBankOfLocal2039 p03 h.local03,
  qrBankOfLocal2039 FixedKey06.p FixedKey06.localWitness,
  qrBankOfLocal2039 FixedKey07.p FixedKey07.localWitness,
  qrBankOfLocal2039 p08 (qrSameWidthOneLocal2039 p08 rfl rfl),
  qrBankOfLocal2039 p09 h.local09,
  qrBankOfLocal2039 FixedKey12.p FixedKey12.localWitness,
  qrBankOfLocal2039 p13 h.local13,
  qrBankOfLocal2039 FixedKey14.p FixedKey14.localWitness,
  qrBankOfLocal2039 p15 h.local15]
def rawBank : List QRRawPairKey2039 := [
  ⟨13,5,⟨1,2,0⟩,⟨1,2,0⟩,false⟩,
  ⟨13,5,⟨1,2,0⟩,⟨1,2,0⟩,true⟩,
  ⟨13,5,⟨1,2,0⟩,⟨1,3,0⟩,false⟩,
  ⟨13,5,⟨1,2,0⟩,⟨3,14,1⟩,false⟩,
  ⟨13,5,⟨1,3,0⟩,⟨1,2,0⟩,false⟩,
  ⟨13,5,⟨1,3,0⟩,⟨1,3,0⟩,false⟩,
  ⟨13,5,⟨1,3,0⟩,⟨1,3,0⟩,true⟩,
  ⟨13,5,⟨1,3,0⟩,⟨3,14,1⟩,false⟩,
  ⟨13,5,⟨3,14,1⟩,⟨1,2,0⟩,false⟩,
  ⟨13,5,⟨3,14,1⟩,⟨1,3,0⟩,false⟩,
  ⟨13,5,⟨3,14,1⟩,⟨3,14,1⟩,false⟩,
  ⟨13,5,⟨3,14,1⟩,⟨3,14,1⟩,true⟩]
theorem entriesKeys (h:Pending2039) : qrBankKeys2039 (entries h)=rawBank := rfl
theorem sameKeys : ∀ g:Fin 3,
    (⟨13,5,qrRegularClassShape2039 shapes g,qrRegularClassShape2039 shapes g,true⟩:QRRawPairKey2039)∈rawBank := by decide +kernel
theorem distinctKeys : ∀ g j:Fin 3,
    (⟨13,5,qrRegularClassShape2039 shapes g,qrRegularClassShape2039 shapes j,false⟩:QRRawPairKey2039)∈rawBank := by decide +kernel
theorem countOK (x:Fin 7) : QRRegularCountsOK2039 shapes 13 21 (185+x.val) 5 x.val (6-x.val) := by
  fin_cases x <;> decide +kernel
def layout (x:Fin 7) : QRLayout2039 13 21 (185+x.val) 5 (x.val+(6-x.val)) :=
  qrRegularLayout2039 shapes (countOK x)
theorem keyCoverage (h:Pending2039) (x:Fin 7) :
    ∀ i j,qrLayoutPairKey2039 (layout x) i j∈qrBankKeys2039 (entries h) := by
  intro i j
  rw [entriesKeys]
  exact qrRegularLayoutCoverage2039 shapes (countOK x) rawBank
    (fun g _=>sameKeys g) (fun g j _ _ _=>distinctKeys g j) i j
theorem orbit (h:Pending2039) (x:Fin 7) (c:ℕ) :
    ∃ mark:Fin 5↪Fin (185+x.val),QROriginalOrbitSeed2039
      (a:=13) (b:=21) (c:=c) (R:=Fin (13-5)) (B:=Fin (21-5)) mark := by
  have hr:185+x.val≤13*21:=by have hx:=x.isLt;omega
  exact qrLayoutOrbitOfBank2039 (layout x) (by decide +kernel)
    (qrRegularLayoutFree2039 shapes (countOK x)) hr (entries h) (keyCoverage h x)
#print axioms entriesKeys
#print axioms sameKeys
#print axioms distinctKeys
#print axioms countOK
#print axioms keyCoverage
#print axioms orbit
end
end RectangularH3.FAOriginalQR2039.W1321Family2039
