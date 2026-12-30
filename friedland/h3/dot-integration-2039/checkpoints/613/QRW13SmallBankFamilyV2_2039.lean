import QRFixedKey09SplitFinalV9_2039
import QRFixedKey13SplitFinalV7_2039
import QRFixedKey15PackedLocalWitnessV5_2039
import QRFixedKey14PackedLocalWitnessV4_2039
import QRRegularLayoutDataV2_2039
import QRBankWitnessRosterV2_2039
import QRSameWidthOneLocalV4_2039
import QRFixedKey00LocalWitnessV2_2039
import QRFixedKey02GenericV2_2039
import QRFixedKey06GenericV2_2039
import QRFixedKey07GenericV2_2039
import QRFixedKey12GenericV2_2039
namespace RectangularH3.FAOriginalQR2039.W13SmallBankFamily2039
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
def entries (h:Pending2039) : List QRBankWitness2039 := [
  qrBankOfLocal2039 FixedKey00.p FixedKey00.localWitness,
  qrBankOfLocal2039 p01 (qrSameWidthOneLocal2039 p01 rfl rfl),
  qrBankOfLocal2039 FixedKey02.p FixedKey02.localWitness,
  qrBankOfLocal2039 p03 h.local03,
  qrBankOfLocal2039 FixedKey06.p FixedKey06.localWitness,
  qrBankOfLocal2039 FixedKey07.p FixedKey07.localWitness,
  qrBankOfLocal2039 p08 (qrSameWidthOneLocal2039 p08 rfl rfl),
  qrBankOfLocal2039 FixedKey09.p FixedKey09.localWitness,
  qrBankOfLocal2039 FixedKey12.p FixedKey12.localWitness,
  qrBankOfLocal2039 FixedKey13.p FixedKey13.localWitness,
  qrBankOfLocal2039 FixedKey14.p FixedKey14.localWitness,
  qrBankOfLocal2039 FixedKey15.p FixedKey15.localWitness]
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
structure XY2039 where
  x : Fin 8
  y : Fin 8
  total : x.val+y.val≤7

def bval (q:XY2039):ℕ := 15+q.x.val+q.y.val
def rval (q:XY2039):ℕ := 125+11*q.x.val+10*q.y.val

theorem countOK (x y:Fin 8) : QRRegularCountsOK2039 shapes 13 (15+x.val+y.val) (125+11*x.val+10*y.val) 5 x.val y.val := by
  fin_cases x <;> fin_cases y <;> decide +kernel

def layout (q:XY2039):QRLayout2039 13 (bval q) (rval q) 5 (q.x.val+q.y.val) :=
  qrRegularLayout2039 shapes (countOK q.x q.y)

theorem keyCoverage (h:Pending2039) (q:XY2039) : ∀ i j,qrLayoutPairKey2039 (layout q) i j∈qrBankKeys2039 (entries h) := by
  intro i j
  rw [entriesKeys]
  exact qrRegularLayoutCoverage2039 shapes (countOK q.x q.y) rawBank
    (fun g _=>sameKeys g) (fun g j _ _ _=>distinctKeys g j) i j

theorem orbit (h:Pending2039) (q:XY2039) (c:ℕ) : ∃ mark:Fin 5↪Fin (rval q),QROriginalOrbitSeed2039
    (a:=13) (b:=bval q) (c:=c) (R:=Fin (13-5)) (B:=Fin (bval q-5)) mark := by
  have hr:rval q≤13*bval q:=by unfold rval bval;omega
  exact qrLayoutOrbitOfBank2039 (layout q) (by decide +kernel)
    (qrRegularLayoutFree2039 shapes (countOK q.x q.y)) hr (entries h) (keyCoverage h q)
#print axioms entriesKeys
#print axioms sameKeys
#print axioms distinctKeys
#print axioms countOK
#print axioms keyCoverage
#print axioms orbit
end
end RectangularH3.FAOriginalQR2039.W13SmallBankFamily2039
