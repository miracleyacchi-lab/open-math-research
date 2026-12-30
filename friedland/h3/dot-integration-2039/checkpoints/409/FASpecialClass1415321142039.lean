import FAV24SpecialRawSeatGate2039
import FAV24RawOwnerDataV152039
open RectangularH3.FA2039S
namespace FASpecialClass1415321142039
set_option maxRecDepth 100000
set_option maxHeartbeats 25000000
def Mdata := #[8,8,8,8,8,8,9,8,8,8,8,8,8,9]
def ddata := #[1,1,1,1,1,2,2,1,1,1,1,1,2,2]
def ngdata := #[1,1,1,1,1,2,1,1,1,1,1,1,2,1]
def kdata := #[#[7],#[7],#[7],#[7],#[7],#[5,3],#[7],#[7],#[7],#[7],#[7],#[7],#[5,3],#[7]]
def qdata := #[#[1],#[1],#[1],#[1],#[1],#[0,0],#[2],#[1],#[1],#[1],#[1],#[1],#[0,0],#[2]]
def sendAdata := #[#[11],#[3],#[4],#[9],#[10],#[12,1],#[2],#[10],#[7],#[0],#[4],#[3],#[5,8],#[1]]
def sendBdata := #[#[11],#[9],#[9],#[9],#[9],#[12,1],#[11],#[9],#[7],#[0],#[9],#[9],#[5,11],#[8]]
def bitsdata := #[#[0],#[2],#[2],#[0],#[2],#[0,0],#[12],#[2],#[0],#[0],#[2],#[2],#[0,2],#[14]]
def normalData := #[#[true],#[true],#[true],#[true],#[true],#[false,true],#[true],#[true],#[true],#[true],#[true],#[true],#[false,true],#[true]]
def specialData := #[#[false],#[false],#[false],#[false],#[false],#[true,false],#[false],#[false],#[false],#[false],#[false],#[false],#[true,false],#[false]]
def classData := #[#[#[0,0,0,0,0,0,0,0]],#[#[0,0,0,0,0,0,0,0]],#[#[0,0,0,0,0,0,0,0]],#[#[0,0,0,0,0,0,0,0]],#[#[0,0,0,0,0,0,0,0]],#[#[0,1,1,2,2],#[0,0,0]],#[#[0,0,0,0,0,0,0,0,0]],#[#[0,0,0,0,0,0,0,0]],#[#[0,0,0,0,0,0,0,0]],#[#[0,0,0,0,0,0,0,0]],#[#[0,0,0,0,0,0,0,0]],#[#[0,0,0,0,0,0,0,0]],#[#[0,1,1,2,2],#[0,0,0]],#[#[0,0,0,0,0,0,0,0,0]]]
def colorData := #[#[#[11,11,11,11,11,11,11,11]],#[#[3,3,3,3,3,3,3,3]],#[#[4,4,4,4,4,4,4,4]],#[#[9,9,9,9,9,9,9,9]],#[#[10,10,10,10,10,10,10,10]],#[#[12,12,12,12,12],#[1,1,1]],#[#[2,2,2,2,2,2,2,2,2]],#[#[10,10,10,10,10,10,10,10]],#[#[7,7,7,7,7,7,7,7]],#[#[0,0,0,0,0,0,0,0]],#[#[4,4,4,4,4,4,4,4]],#[#[3,3,3,3,3,3,3,3]],#[#[5,5,5,5,5],#[8,8,8]],#[#[1,1,1,1,1,1,1,1,1]]]
def maxArmData := #[1,2,2,1,1,4,0,1,2,1,1,2,4,0]
def finA (n:ℕ) : Fin 14 := ⟨n%14, Nat.mod_lt _ (by decide)⟩
def base : RawOwnerData2039 14 15 114 where
  M := fun i=>Mdata[i.val]!
  d := fun i=>ddata[i.val]!
  ng := fun i=>ngdata[i.val]!
  k := fun i g=>(kdata[i.val]!)[g.val]!
  q := fun i g=>(qdata[i.val]!)[g.val]!
  sendA := fun i g=>finA ((sendAdata[i.val]!)[g.val]!)
  sendB := fun i g=>finA ((sendBdata[i.val]!)[g.val]!)
  bits := fun i g=>(bitsdata[i.val]!)[g.val]!
theorem owner_ok : base.ownerOK := by decide +kernel
def P := base.toPlan owner_ok
open RawOwnerPlan2039.RawClasses
def classes : P.RawClasses where
  normal := fun h=>(normalData[h.1.val]!)[h.2.val]!
  special := fun h=>(specialData[h.1.val]!)[h.2.val]!
  disjoint := by decide +kernel
  cls := fun h u=>((classData[h.1.val]!)[h.2.val]!)[u.val]!
  color := fun h u=>finA (((colorData[h.1.val]!)[h.2.val]!)[u.val]!)
  colorClass := by decide +kernel
  colorAway := by decide +kernel
def maxArm (g:Fin 14):ℕ := maxArmData[g.val]!
theorem room_ok : classes.roomOK 32 := by decide +kernel
theorem numeric_ok : classes.numericOK 32 maxArm := by decide +kernel
theorem grid_actual : GridSpan 14 15 32 114 := classes.grid_of_raw_class_numeric 32 maxArm room_ok numeric_ok
#print axioms owner_ok
#print axioms room_ok
#print axioms numeric_ok
#print axioms grid_actual
end FASpecialClass1415321142039
