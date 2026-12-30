import Packet34Arms2039
import Mathlib.Data.Fintype.BigOperators
open scoped BigOperators
namespace FAHall2039.FAFullPacket1335
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 100000
abbrev Owner := Fin 13
abbrev Label := Fin 101
def MData : Array Nat := #[7, 8, 8, 8, 7, 8, 8, 8, 7, 8, 8, 8, 8]
def M (i:Owner):Nat := MData[i.val]!
def dData : Array Nat := #[2, 3, 3, 2, 2, 3, 3, 2, 2, 3, 3, 3, 2]
def d (i:Owner):Nat := dData[i.val]!
def startData : Array Nat := #[0, 7, 15, 23, 31, 38, 46, 54, 62, 69, 77, 85, 93]
def start (i:Owner):Nat := startData[i.val]!
def ngData : Array Nat := #[1, 1, 1, 2, 2, 1, 1, 2, 2, 1, 1, 1, 2]
def ng (i:Owner):Nat := ngData[i.val]!
def NData : Array Nat := #[86, 86, 85, 85, 86, 86, 85, 85, 86, 86, 85, 85, 85]
def N (i:Owner):Nat := NData[i.val]!
def KData : Array Nat := #[6, 5, 5, 5, 6, 5, 5, 5, 6, 5, 5, 5, 5]
def K (i:Owner):Nat := KData[i.val]!
def ellData : Array Nat := #[20, 20, 19, 19, 20, 20, 19, 19, 20, 20, 19, 19, 19]
def ell (i:Owner):Nat := ellData[i.val]!
def ZData : Array Nat := #[37, 17, 14, 13, 37, 18, 13, 14, 37, 17, 14, 13, 14]
def Z (i:Owner):Nat := ZData[i.val]!
def XgapData : Array Nat := #[34, 14, 10, 10, 34, 14, 10, 10, 34, 14, 10, 10, 10]
def Xgap (i:Owner):Nat := XgapData[i.val]!
def pData : Array (Array Nat) := #[#[7], #[8], #[8], #[3, 5], #[3, 4], #[8], #[8], #[3, 5], #[4, 3], #[8], #[8], #[8], #[3, 5]]
def p (i:Owner)(j:Fin (ng i)):Nat := pData[i.val]![j.val]!
def mainData : Array (Array Nat) := #[#[6], #[8], #[7], #[3, 3], #[3, 3], #[8], #[5], #[3, 3], #[4, 3], #[5], #[7], #[8], #[3, 3]]
def main (i:Owner)(j:Fin (ng i)):Nat := mainData[i.val]![j.val]!
def tailData : Array (Array Nat) := #[#[1], #[0], #[1], #[0, 2], #[0, 1], #[0], #[3], #[0, 2], #[0, 0], #[3], #[1], #[0], #[0, 2]]
def tail (i:Owner)(j:Fin (ng i)):Nat := tailData[i.val]![j.val]!
def maskData : Array (Array Nat) := #[#[1], #[3], #[4], #[0, 4], #[0, 1], #[6], #[32], #[0, 0], #[0, 0], #[22], #[7], #[2], #[0, 5]]
def mask (i:Owner)(j:Fin (ng i)):Nat := maskData[i.val]![j.val]!
def gstartData : Array (Array Nat) := #[#[0], #[0], #[0], #[0, 3], #[0, 3], #[0], #[0], #[0, 3], #[0, 4], #[0], #[0], #[0], #[0, 3]]
def gstart (i:Owner)(j:Fin (ng i)):Nat := gstartData[i.val]![j.val]!
def sentAData : Array (Array Nat) := #[#[7], #[6], #[19], #[6, 7], #[6, 4], #[10], #[23], #[6, 10], #[8, 6], #[13], #[3], #[16], #[6, 3]]
def sentA (i:Owner)(j:Fin (ng i)):Nat := sentAData[i.val]![j.val]!
def sentBData : Array (Array Nat) := #[#[7], #[18], #[5], #[0, 3], #[0, 4], #[14], #[1], #[0, 0], #[0, 0], #[11], #[21], #[8], #[0, 7]]
def sentB (i:Owner)(j:Fin (ng i)):Nat := sentBData[i.val]![j.val]!
def armsAData : Array (Array (Array Nat)) := #[#[#[0, 1, 1, 1, 1, 1, 2]], #[#[0, 0, 1, 1, 1, 1, 1, 1]], #[#[3, 3, 2, 2, 2, 2, 2, 3]], #[#[2, 2, 2], #[2, 2, 2, 0, 1]], #[#[2, 2, 2], #[0, 1, 1, 2]], #[#[3, 1, 1, 1, 1, 1, 1, 1]], #[#[3, 3, 3, 3, 3, 3, 3, 2]], #[#[2, 2, 2], #[2, 2, 2, 2, 2]], #[#[2, 2, 2, 2], #[2, 2, 2]], #[#[3, 1, 1, 1, 1, 3, 1, 2]], #[#[0, 0, 0, 0, 0, 0, 0, 3]], #[#[3, 1, 2, 2, 2, 2, 2, 2]], #[#[2, 2, 2], #[0, 1, 1, 0, 1]]]
def armsA (i:Owner)(j:Fin (ng i))(v:Fin (p i j)):Nat := armsAData[i.val]![j.val]![v.val]!
def armsBData : Array (Array (Array Nat)) := #[#[#[2, 1, 1, 1, 1, 1, 0]], #[#[3, 3, 2, 2, 2, 2, 2, 2]], #[#[0, 0, 1, 1, 1, 1, 1, 0]], #[#[0, 0, 0], #[0, 0, 0, 2, 1]], #[#[0, 0, 0], #[2, 1, 1, 0]], #[#[0, 2, 2, 2, 2, 2, 2, 2]], #[#[0, 0, 0, 0, 0, 0, 0, 1]], #[#[0, 0, 0], #[0, 0, 0, 0, 0]], #[#[0, 0, 0, 0], #[0, 0, 0]], #[#[0, 2, 2, 2, 2, 0, 2, 1]], #[#[3, 3, 3, 3, 3, 3, 3, 0]], #[#[0, 2, 1, 1, 1, 1, 1, 1]], #[#[0, 0, 0], #[2, 1, 1, 2, 1]]]
def armsB (i:Owner)(j:Fin (ng i))(v:Fin (p i j)):Nat := armsBData[i.val]![j.val]![v.val]!

def prev (i:Owner):Owner := ⟨(i.val+12)%13,by omega⟩
def next (i:Owner):Owner := ⟨(i.val+1)%13,by omega⟩
def next2 (i:Owner):Owner := ⟨(i.val+2)%13,by omega⟩
def next3 (i:Owner):Owner := ⟨(i.val+3)%13,by omega⟩

theorem owner_formula : ∀ i:Owner, M i=((i.val+1)*101/13)-(i.val*101/13) := by decide +kernel
theorem degree_formula : ∀ i:Owner, d i=M i+M (next i)-13 := by decide +kernel
theorem receiver_formula : ∀ g:Owner,
    K g=13-M g ∧ ell g=35-13-d (prev g) ∧ N g=101-13-d (prev g) ∧
      Xgap g=K g*ell g-N g := by decide +kernel
theorem owner_mass : (∑ i:Owner,M i)=101 := by decide +kernel

end FAHall2039.FAFullPacket1335
