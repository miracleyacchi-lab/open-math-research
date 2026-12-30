import QRDistinctPlanEvidenceV2_2039
import Mathlib.Data.Fin.VecNotation

/- Actual old QR bank key 1839 structural coordinate allocation only.
   Each source group has explicit assigned/private/last/target-private
   labels. Ten exact kernel checks, no dense rank computation. -/
namespace RectangularH3.FAOriginalQR2039.QRDistinctEvidence18392039
open RectangularH3.FBOriginalV24
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

def pair : QRPairSpec2039 where
  a:=23
  k:=6
  src:=⟨4,28,1⟩
  dst:=⟨4,28,1⟩
  same:=false
  hk:=by decide +kernel
  gate:=by decide +kernel

def supportMask : Fin 12→ℕ:=![3,12,16,32,3,12,16,32,3,12,16,32]
def goodMask : Fin 12→ℕ:=![330117343809434739973100031,17592169332480,295147887587167764480,4951759861993615920259399680,330117343809434739973100031,17592169332480,295147887587167764480,4951759861993615920259399680,330117343809434739973100031,17592169332480,295147887587167764480,4951759861993615920259399680]

def plan : QRGroupPlanData2039 pair where
  ng:=12
  leaderCol:=![1,1,1,1,2,2,2,2,3,3,3,3]
  support g:=Finset.univ.filter (fun i=>Nat.testBit (supportMask g) i.val=true)
  assign:=![some 1,some 5,some 9,some 1,some 5,some 9,some 1,some 5,some 9,some 1,some 5,some 9,some 1,some 5,some 9,some 2,some 6,some 10,some 2,some 6,some 10,some 2,some 6,some 10,some 2,some 6,some 10,some 2,some 6,some 10,some 2,some 6,some 10,some 3,some 7,some 11,some 3,some 7,some 11,some 3,some 7,some 11,some 3,some 7,some 11,some 3,some 7,some 11,some 3,some 7,some 11]
  good g:=Finset.univ.filter (fun d=>Nat.testBit (goodMask g) (d.1.val*4+d.2.val)=true)

def ev : QRGroupPlanEvidence2039 pair plan where
  assigned:=![![none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none],![none,none,none,none,none,none,some 0,some 3,some 6,some 9,some 12,none,none,none,none,none,none,none,none,none,none,none,none],![none,none,none,none,none,none,none,none,none,none,none,some 15,some 18,some 21,some 24,some 27,some 30,none,none,none,none,none,none],![none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 33,some 36,some 39,some 42,some 45,some 48],![none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none],![none,none,none,none,none,none,some 1,some 4,some 7,some 10,some 13,none,none,none,none,none,none,none,none,none,none,none,none],![none,none,none,none,none,none,none,none,none,none,none,some 16,some 19,some 22,some 25,some 28,some 31,none,none,none,none,none,none],![none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 34,some 37,some 40,some 43,some 46,some 49],![none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none],![none,none,none,none,none,none,some 2,some 5,some 8,some 11,some 14,none,none,none,none,none,none,none,none,none,none,none,none],![none,none,none,none,none,none,none,none,none,none,none,some 17,some 20,some 23,some 26,some 29,some 32,none,none,none,none,none,none],![none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 35,some 38,some 41,some 44,some 47,some 50]]
  privateRow:=![![some (.inl (0,0)),some (.inl (1,0)),none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none],![none,none,some (.inl (2,0)),some (.inl (3,0)),none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none],![none,none,none,none,some (.inl (4,0)),none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none],![none,none,none,none,none,some (.inl (5,0)),none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none],![some (.inl (0,1)),some (.inl (1,1)),none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none],![none,none,some (.inl (2,1)),some (.inl (3,1)),none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none],![none,none,none,none,some (.inl (4,1)),none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none],![none,none,none,none,none,some (.inl (5,1)),none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none],![some (.inl (0,2)),some (.inl (1,2)),none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none],![none,none,some (.inl (2,2)),some (.inl (3,2)),none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none],![none,none,none,none,some (.inl (4,2)),none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none],![none,none,none,none,none,some (.inl (5,2)),none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]]
  lastRow:=![![false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],![false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],![false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],![false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],![false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],![false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],![false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],![false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],![false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],![false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],![false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],![false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]]
  targetPrivate:=![some (.inl (1,0)),none,none,none,some (.inl (1,1)),none,none,none,some (.inl (1,2)),none,none,none]

theorem ok : QRGroupEvidenceOK2039 pair plan ev := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

theorem witness : QRLocalWitness2039 pair:=
  qrGroupEvidenceSound2039 pair plan ev ok

#print axioms ok
#print axioms witness
end RectangularH3.FAOriginalQR2039.QRDistinctEvidence18392039
