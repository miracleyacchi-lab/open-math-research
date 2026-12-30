import QRDistinctPlanEvidenceV2_2039
import Mathlib.Data.Fin.VecNotation

/- Actual old QR bank key 0 structural coordinate allocation only.
   Each source group has explicit assigned/private/last/target-private
   labels. Ten exact kernel checks, no dense rank computation. -/
namespace RectangularH3.FAOriginalQR2039.QRDistinctEvidence02039
open RectangularH3.FBOriginalV24
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

def pair : QRPairSpec2039 where
  a:=13
  k:=5
  src:=⟨1,2,0⟩
  dst:=⟨1,2,0⟩
  same:=false
  hk:=by decide +kernel
  gate:=by decide +kernel

def supportMask : Fin 3→ℕ:=![7,8,16]
def goodMask : Fin 3→ℕ:=![2023,2056,4112]

def plan : QRGroupPlanData2039 pair where
  ng:=3
  leaderCol:=![0,0,0]
  support g:=Finset.univ.filter (fun i=>Nat.testBit (supportMask g) i.val=true)
  assign:=![some 0,some 0,some 0,some 0,some 0,some 0,some 1,some 2]
  good g:=Finset.univ.filter (fun d=>Nat.testBit (goodMask g) (d.1.val*1+d.2.val)=true)

def ev : QRGroupPlanEvidence2039 pair plan where
  assigned:=![![none,none,none,none,none,some 0,some 1,some 2,some 3,some 4,some 5,none,none],![none,none,none,none,none,none,none,none,none,none,none,some 6,none],![none,none,none,none,none,none,none,none,none,none,none,none,some 7]]
  privateRow:=![![some (.inl (0,0)),some (.inl (1,0)),some (.inl (2,0)),none,none,none,none,none,none,none,none,none,none],![none,none,none,some (.inl (3,0)),none,none,none,none,none,none,none,none,none],![none,none,none,none,some (.inl (4,0)),none,none,none,none,none,none,none,none]]
  lastRow:=![![false,false,false,false,false,false,false,false,false,false,false,false,false],![false,false,false,false,false,false,false,false,false,false,false,false,false],![false,false,false,false,false,false,false,false,false,false,false,false,false]]
  targetPrivate:=![none,none,none]

theorem ok : QRGroupEvidenceOK2039 pair plan ev := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

theorem witness : QRLocalWitness2039 pair:=
  qrGroupEvidenceSound2039 pair plan ev ok

#print axioms ok
#print axioms witness
end RectangularH3.FAOriginalQR2039.QRDistinctEvidence02039
