import FBSameMarkedLayout2039
open scoped BigOperators
namespace RectangularH3.FBOriginalV24.SM25

def groupData : Array (Nat) := #[0,0,0,0,1,1,1,1,1,2,2,2,2,2,3,3,3,3,3,4,4,4,4,4,5,5,5,5,6,6,6,6,6,7,7,7,7,7,8,8,8,8,8,9,9,9,9,9,10,10,10,10,10,11,11,11,11,11,11,12,12,12,12,12,12,13,13,13,13,13,13]
def baseData : Array (Nat) := #[3,8,13,18,23,27,32,37,42,47,52,58,64,70]
def colorData : Array (Nat) := #[1,1,1,1,1,2,2,2,2,2,3,3,3,3]
def donorData : Array (Nat) := #[2,2,2,2,2,3,3,3,3,3,1,1,1,1]
def thirdData : Array (Nat) := #[3,3,3,3,3,1,1,1,1,1,2,2,2,2]
def freeLabelData : Array (Array Nat) := #[#[0,24,48],#[1,25,49],#[2,26,50],#[4,28,51],#[5,29,53],#[6,30,54],#[7,31,55],#[9,33,56],#[10,34,57],#[11,35,59],#[12,36,60],#[14,38,61],#[15,39,62],#[16,40,63],#[17,41,65],#[19,43,66],#[20,44,67],#[21,45,68],#[22,46,69]]
def freeOfData : Array (Array Nat) := #[#[0,0],#[1,0],#[2,0],#[0,0],#[3,0],#[4,0],#[5,0],#[6,0],#[0,0],#[7,0],#[8,0],#[9,0],#[10,0],#[0,0],#[11,0],#[12,0],#[13,0],#[14,0],#[0,0],#[15,0],#[16,0],#[17,0],#[18,0],#[0,0],#[0,1],#[1,1],#[2,1],#[0,0],#[3,1],#[4,1],#[5,1],#[6,1],#[0,0],#[7,1],#[8,1],#[9,1],#[10,1],#[0,0],#[11,1],#[12,1],#[13,1],#[14,1],#[0,0],#[15,1],#[16,1],#[17,1],#[18,1],#[0,0],#[0,2],#[1,2],#[2,2],#[3,2],#[0,0],#[4,2],#[5,2],#[6,2],#[7,2],#[8,2],#[0,0],#[9,2],#[10,2],#[11,2],#[12,2],#[13,2],#[0,0],#[14,2],#[15,2],#[16,2],#[17,2],#[18,2],#[0,0]]
def alphaData : Array (Array Bool) := #[#[false,true,true,true,true,true,false,false,false,false,false,false,false,false],#[true,false,true,true,true,true,false,false,false,false,false,false,false,false],#[true,true,false,true,true,true,false,false,false,false,false,false,false,false],#[true,true,true,false,true,true,false,false,false,false,false,false,false,false],#[true,true,true,true,false,true,false,false,false,false,false,false,false,false],#[false,false,false,false,false,false,true,true,true,true,true,false,false,false],#[false,false,false,false,false,true,false,true,true,true,true,false,false,false],#[false,false,false,false,false,true,true,false,true,true,true,false,false,false],#[false,false,false,false,false,true,true,true,false,true,true,false,false,false],#[false,false,false,false,false,true,true,true,true,false,true,false,false,false],#[true,false,false,false,false,false,false,false,false,false,false,true,true,true],#[true,false,false,false,false,false,false,false,false,false,true,false,true,true],#[true,false,false,false,false,false,false,false,false,false,true,true,false,true],#[true,false,false,false,false,false,false,false,false,false,true,true,true,false]]
def slotData : Array (Array Nat) := #[#[6,7,8,0,9,10,11,12,1,13,14,15,16,2,17,18,19,20,3,21,22,23,24,4,9,10,11,5,12,13,14,15,5,16,17,18,19,1,20,21,22,23,2,24,3,4,25,25,9,10,11,12,1,13,14,15,16,17,2,18,19,20,21,22,3,23,24,4,5,25,25],#[10,11,12,1,6,7,8,9,0,13,14,15,16,2,17,18,19,20,3,21,22,23,24,4,10,11,12,5,13,14,15,16,5,17,18,19,20,1,21,22,23,24,2,3,4,25,25,25,10,11,12,13,1,14,15,16,17,18,2,19,20,21,22,23,3,24,4,5,25,25,25],#[10,11,12,1,13,14,15,16,2,6,7,8,9,0,17,18,19,20,3,21,22,23,24,4,10,11,12,5,13,14,15,16,5,17,18,19,20,1,21,22,23,24,2,3,4,25,25,25,10,11,12,13,1,14,15,16,17,18,2,19,20,21,22,23,3,24,4,5,25,25,25],#[10,11,12,1,13,14,15,16,2,17,18,19,20,3,6,7,8,9,0,21,22,23,24,4,10,11,12,5,13,14,15,16,5,17,18,19,20,1,21,22,23,24,2,3,4,25,25,25,10,11,12,13,1,14,15,16,17,18,2,19,20,21,22,23,3,24,4,5,25,25,25],#[10,11,12,1,13,14,15,16,2,17,18,19,20,3,21,22,23,24,4,6,7,8,9,0,10,11,12,5,13,14,15,16,5,17,18,19,20,1,21,22,23,24,2,3,4,25,25,25,10,11,12,13,1,14,15,16,17,18,2,19,20,21,22,23,3,24,4,5,25,25,25],#[9,10,11,1,12,13,14,15,2,16,17,18,19,3,20,21,22,23,4,24,5,25,25,25,6,7,8,0,9,10,11,12,1,13,14,15,16,2,17,18,19,20,3,21,22,23,24,4,9,10,11,12,5,13,14,15,16,17,5,18,19,20,21,22,1,23,24,2,3,4,25],#[10,11,12,1,13,14,15,16,2,17,18,19,20,3,21,22,23,24,4,5,25,25,25,25,10,11,12,1,6,7,8,9,0,13,14,15,16,2,17,18,19,20,3,21,22,23,24,4,10,11,12,13,5,14,15,16,17,18,5,19,20,21,22,23,1,24,2,3,4,25,25],#[10,11,12,1,13,14,15,16,2,17,18,19,20,3,21,22,23,24,4,5,25,25,25,25,10,11,12,1,13,14,15,16,2,6,7,8,9,0,17,18,19,20,3,21,22,23,24,4,10,11,12,13,5,14,15,16,17,18,5,19,20,21,22,23,1,24,2,3,4,25,25],#[10,11,12,1,13,14,15,16,2,17,18,19,20,3,21,22,23,24,4,5,25,25,25,25,10,11,12,1,13,14,15,16,2,17,18,19,20,3,6,7,8,9,0,21,22,23,24,4,10,11,12,13,5,14,15,16,17,18,5,19,20,21,22,23,1,24,2,3,4,25,25],#[10,11,12,1,13,14,15,16,2,17,18,19,20,3,21,22,23,24,4,5,25,25,25,25,10,11,12,1,13,14,15,16,2,17,18,19,20,3,21,22,23,24,4,6,7,8,9,0,10,11,12,13,5,14,15,16,17,18,5,19,20,21,22,23,1,24,2,3,4,25,25],#[5,10,11,4,12,13,14,15,4,16,17,18,19,5,20,21,22,23,1,24,2,3,25,25,10,11,12,1,13,14,15,16,2,17,18,19,20,3,21,22,23,24,4,5,25,25,25,25,6,7,8,9,0,10,11,12,13,14,1,15,16,17,18,19,2,20,21,22,23,24,3],#[5,11,12,4,13,14,15,16,4,17,18,19,20,5,21,22,23,24,1,2,3,25,25,25,11,12,13,1,14,15,16,17,2,18,19,20,21,3,22,23,24,4,5,25,25,25,25,25,11,12,13,14,1,6,7,8,9,10,0,15,16,17,18,19,2,20,21,22,23,24,3],#[5,11,12,4,13,14,15,16,4,17,18,19,20,5,21,22,23,24,1,2,3,25,25,25,11,12,13,1,14,15,16,17,2,18,19,20,21,3,22,23,24,4,5,25,25,25,25,25,11,12,13,14,1,15,16,17,18,19,2,6,7,8,9,10,0,20,21,22,23,24,3],#[5,11,12,4,13,14,15,16,4,17,18,19,20,5,21,22,23,24,1,2,3,25,25,25,11,12,13,1,14,15,16,17,2,18,19,20,21,3,22,23,24,4,5,25,25,25,25,25,11,12,13,14,1,15,16,17,18,19,2,20,21,22,23,24,3,6,7,8,9,10,0]]
def inHData : Array (Array Bool) := #[#[true,false,false,false,false,false,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],#[true,false,false,false,false,false,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],#[true,false,false,false,false,false,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],#[true,false,false,false,false,false,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],#[true,false,false,false,false,false,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],#[true,false,false,false,false,false,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],#[true,false,false,false,false,false,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],#[true,false,false,false,false,false,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],#[true,false,false,false,false,false,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],#[true,false,false,false,false,false,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],#[true,false,false,false,false,false,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],#[true,false,false,false,false,false,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false],#[true,false,false,false,false,false,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false],#[true,false,false,false,false,false,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false]]
def goodData : Array (Array Bool) := #[#[false,true,true,true,true,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true],#[false,true,true,true,true,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true],#[false,true,true,true,true,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true],#[false,true,true,true,true,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true],#[false,true,true,true,true,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true],#[false,true,true,true,true,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true],#[false,true,true,true,true,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true],#[false,true,true,true,true,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true],#[false,true,true,true,true,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true],#[false,true,true,true,true,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true],#[false,true,true,true,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true],#[false,true,true,true,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true],#[false,true,true,true,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true],#[false,true,true,true,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true]]
def targetLabelData : Array (Array Nat) := #[#[3,0,0,0,0,0,0,1,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[8,0,0,0,0,0,4,5,6,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[13,0,0,0,0,0,9,10,11,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[18,0,0,0,0,0,14,15,16,17,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[23,0,0,0,0,0,19,20,21,22,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[27,0,0,0,0,0,24,25,26,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[32,0,0,0,0,0,28,29,30,31,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[37,0,0,0,0,0,33,34,35,36,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[42,0,0,0,0,0,38,39,40,41,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[47,0,0,0,0,0,43,44,45,46,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[52,0,0,0,0,0,48,49,50,51,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[58,0,0,0,0,0,53,54,55,56,57,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[64,0,0,0,0,0,59,60,61,62,63,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[70,0,0,0,0,0,65,66,67,68,69,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def ownLabelData : Array (Array Nat) := #[#[0,8,13,18,23,0,0,0,0,4,5,6,7,9,10,11,12,14,15,16,17,19,20,21,22],#[0,3,13,18,23,0,0,0,0,0,0,1,2,9,10,11,12,14,15,16,17,19,20,21,22],#[0,3,8,18,23,0,0,0,0,0,0,1,2,4,5,6,7,14,15,16,17,19,20,21,22],#[0,3,8,13,23,0,0,0,0,0,0,1,2,4,5,6,7,9,10,11,12,19,20,21,22],#[0,3,8,13,18,0,0,0,0,0,0,1,2,4,5,6,7,9,10,11,12,14,15,16,17],#[0,32,37,42,47,0,0,0,0,28,29,30,31,33,34,35,36,38,39,40,41,43,44,45,46],#[0,27,37,42,47,0,0,0,0,0,24,25,26,33,34,35,36,38,39,40,41,43,44,45,46],#[0,27,32,42,47,0,0,0,0,0,24,25,26,28,29,30,31,38,39,40,41,43,44,45,46],#[0,27,32,37,47,0,0,0,0,0,24,25,26,28,29,30,31,33,34,35,36,43,44,45,46],#[0,27,32,37,42,0,0,0,0,0,24,25,26,28,29,30,31,33,34,35,36,38,39,40,41],#[0,58,64,70,0,0,0,0,0,0,53,54,55,56,57,59,60,61,62,63,65,66,67,68,69],#[0,52,64,70,0,0,0,0,0,0,0,48,49,50,51,59,60,61,62,63,65,66,67,68,69],#[0,52,58,70,0,0,0,0,0,0,0,48,49,50,51,53,54,55,56,57,65,66,67,68,69],#[0,52,58,64,0,0,0,0,0,0,0,48,49,50,51,53,54,55,56,57,59,60,61,62,63]]
def donorLabelData : Array (Array Nat) := #[#[0,37,42,44,45,0,0,0,0,24,25,26,28,29,30,31,33,34,35,36,38,39,40,41,43],#[0,37,42,43,44,0,0,0,0,0,24,25,26,28,29,30,31,33,34,35,36,38,39,40,41],#[0,37,42,43,44,0,0,0,0,0,24,25,26,28,29,30,31,33,34,35,36,38,39,40,41],#[0,37,42,43,44,0,0,0,0,0,24,25,26,28,29,30,31,33,34,35,36,38,39,40,41],#[0,37,42,43,44,0,0,0,0,0,24,25,26,28,29,30,31,33,34,35,36,38,39,40,41],#[0,64,67,68,69,0,0,0,0,48,49,50,51,53,54,55,56,57,59,60,61,62,63,65,66],#[0,64,66,67,68,0,0,0,0,0,48,49,50,51,53,54,55,56,57,59,60,61,62,63,65],#[0,64,66,67,68,0,0,0,0,0,48,49,50,51,53,54,55,56,57,59,60,61,62,63,65],#[0,64,66,67,68,0,0,0,0,0,48,49,50,51,53,54,55,56,57,59,60,61,62,63,65],#[0,64,66,67,68,0,0,0,0,0,48,49,50,51,53,54,55,56,57,59,60,61,62,63,65],#[0,18,20,21,0,0,0,0,0,0,1,2,4,5,6,7,9,10,11,12,14,15,16,17,19],#[0,18,19,20,0,0,0,0,0,0,0,1,2,4,5,6,7,9,10,11,12,14,15,16,17],#[0,18,19,20,0,0,0,0,0,0,0,1,2,4,5,6,7,9,10,11,12,14,15,16,17],#[0,18,19,20,0,0,0,0,0,0,0,1,2,4,5,6,7,9,10,11,12,14,15,16,17]]
def badZeroLabelData : Array (Array Nat) := #[#[0,0,0,0,0,32,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,32,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,32,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,32,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,32,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,58,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,58,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,58,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,58,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,58,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,8,13,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,8,13,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,8,13,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,8,13,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def badOneLabelData : Array (Array Nat) := #[#[0,0,0,0,0,27,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,27,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,27,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,27,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,27,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,52,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,52,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,52,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,52,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,52,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def thirdLabelData : Array (Array Nat) := #[#[0,52,58,64,67,68,0,0,0,48,49,50,51,53,54,55,56,57,59,60,61,62,63,65,66],#[0,52,58,64,66,67,0,0,0,0,48,49,50,51,53,54,55,56,57,59,60,61,62,63,65],#[0,52,58,64,66,67,0,0,0,0,48,49,50,51,53,54,55,56,57,59,60,61,62,63,65],#[0,52,58,64,66,67,0,0,0,0,48,49,50,51,53,54,55,56,57,59,60,61,62,63,65],#[0,52,58,64,66,67,0,0,0,0,48,49,50,51,53,54,55,56,57,59,60,61,62,63,65],#[0,3,8,13,18,20,0,0,0,0,1,2,4,5,6,7,9,10,11,12,14,15,16,17,19],#[0,3,8,13,18,19,0,0,0,0,0,1,2,4,5,6,7,9,10,11,12,14,15,16,17],#[0,3,8,13,18,19,0,0,0,0,0,1,2,4,5,6,7,9,10,11,12,14,15,16,17],#[0,3,8,13,18,19,0,0,0,0,0,1,2,4,5,6,7,9,10,11,12,14,15,16,17],#[0,3,8,13,18,19,0,0,0,0,0,1,2,4,5,6,7,9,10,11,12,14,15,16,17],#[0,27,32,37,42,43,0,0,0,0,24,25,26,28,29,30,31,33,34,35,36,38,39,40,41],#[0,27,32,37,41,42,0,0,0,0,0,24,25,26,28,29,30,31,33,34,35,36,38,39,40],#[0,27,32,37,41,42,0,0,0,0,0,24,25,26,28,29,30,31,33,34,35,36,38,39,40],#[0,27,32,37,41,42,0,0,0,0,0,24,25,26,28,29,30,31,33,34,35,36,38,39,40]]

def group (i:Fin 71):Fin 14:=⟨groupData[i.val]!%14,Nat.mod_lt _ (by decide)⟩
def base (i:Fin 14):Fin 71:=⟨baseData[i.val]!%71,Nat.mod_lt _ (by decide)⟩
def color (i:Fin 14):Fin 4:=⟨colorData[i.val]!%4,Nat.mod_lt _ (by decide)⟩
def donor (i:Fin 14):Fin 4:=⟨donorData[i.val]!%4,Nat.mod_lt _ (by decide)⟩
def third (i:Fin 14):Fin 4:=⟨thirdData[i.val]!%4,Nat.mod_lt _ (by decide)⟩
def freeLabel (u:SMFree 25):Fin 71:=⟨(freeLabelData[u.1.val]!)[u.2.val]!%71,Nat.mod_lt _ (by decide)⟩
def freeOf (l:Fin 71):SMFree 25:=
  (⟨(freeOfData[l.val]!)[0]!%19,Nat.mod_lt _ (by decide)⟩,
   ⟨(freeOfData[l.val]!)[1]!%3,Nat.mod_lt _ (by decide)⟩)
def alpha (g h:Fin 14):Bool:=(alphaData[g.val]!)[h.val]!
def slot (g:Fin 14) (l:Fin 71):Option (Fin 25):=
  let z:=(slotData[g.val]!)[l.val]!
  if h:z<25 then some ⟨z,h⟩ else none
def inH (g:Fin 14) (i:Fin 25):Bool:=(inHData[g.val]!)[i.val]!
def good (g:Fin 14) (i:Fin 25):Bool:=(goodData[g.val]!)[i.val]!
def targetLabel (g:Fin 14) (i:Fin 25):Fin 71:=⟨(targetLabelData[g.val]!)[i.val]!%71,Nat.mod_lt _ (by decide)⟩
def ownLabel (g:Fin 14) (i:Fin 25):Fin 71:=⟨(ownLabelData[g.val]!)[i.val]!%71,Nat.mod_lt _ (by decide)⟩
def donorLabel (g:Fin 14) (i:Fin 25):Fin 71:=⟨(donorLabelData[g.val]!)[i.val]!%71,Nat.mod_lt _ (by decide)⟩
def badZeroLabel (g:Fin 14) (i:Fin 25):Fin 71:=⟨(badZeroLabelData[g.val]!)[i.val]!%71,Nat.mod_lt _ (by decide)⟩
def badOneLabel (g:Fin 14) (i:Fin 25):Fin 71:=⟨(badOneLabelData[g.val]!)[i.val]!%71,Nat.mod_lt _ (by decide)⟩
def thirdLabel (g:Fin 14) (i:Fin 25):Fin 71:=⟨(thirdLabelData[g.val]!)[i.val]!%71,Nat.mod_lt _ (by decide)⟩
theorem base_group : ∀ g:Fin 14,group (base g)=g:=by
  decide +kernel
theorem color_ne_zero : ∀ g:Fin 14,color g≠0:=by
  decide +kernel
theorem donor_ne_zero : ∀ g:Fin 14,donor g≠0:=by
  decide +kernel
theorem third_ne_zero : ∀ g:Fin 14,third g≠0:=by
  decide +kernel
theorem colors_cover : ∀ (g:Fin 14) (b:Fin 4),b=0∨b=color g∨b=donor g∨b=third g:=by
  decide +kernel
theorem free_nonbase : ∀ u:SMFree 25,freeLabel u≠base (group (freeLabel u)):=by
  decide +kernel
theorem free_color : ∀ u:SMFree 25,(color (group (freeLabel u))).val=u.2.val+1:=by
  decide +kernel
theorem free_left : ∀ u:SMFree 25,freeOf (freeLabel u)=u:=by
  decide +kernel
theorem free_right : ∀ l:Fin 71,l≠base (group l)→freeLabel (freeOf l)=l:=by
  decide +kernel
theorem base_slot_marked : ∀ (g h:Fin 14) (i:Fin 25),slot g (base h)=some i→i.val<6:=by
  decide +kernel
theorem target_alpha : ∀ g:Fin 14,alpha g g=false:=by
  decide +kernel
theorem target_read : ∀ (g:Fin 14) (i:Fin 25),inH g i=true→group (targetLabel g i)=g ∧ slot g (targetLabel g i)=some i:=by
  decide +kernel
theorem own_read : ∀ (g:Fin 14) (i:Fin 25),inH g i=false→good g i=true→color (group (ownLabel g i))=color g ∧ alpha g (group (ownLabel g i))=true ∧ slot g (ownLabel g i)=some i:=by
  decide +kernel
theorem donor_read : ∀ (g:Fin 14) (i:Fin 25),inH g i=false→good g i=true→color (group (donorLabel g i))=donor g ∧ slot g (donorLabel g i)=some i:=by
  decide +kernel
theorem bad_zero_read : ∀ (g:Fin 14) (i:Fin 25),inH g i=false→good g i=false→color (group (badZeroLabel g i))=donor g ∧ alpha g (group (badZeroLabel g i))=false ∧ slot g (badZeroLabel g i)=some i:=by
  decide +kernel
theorem bad_one_read : ∀ (g:Fin 14) (i:Fin 25),inH g i=false→good g i=false→color (group (badOneLabel g i))=donor g ∧ alpha g (group (badOneLabel g i))=true ∧ slot g (badOneLabel g i)=some i:=by
  decide +kernel
theorem third_read : ∀ (g:Fin 14) (i:Fin 25),inH g i=false→color (group (thirdLabel g i))=third g ∧ alpha g (group (thirdLabel g i))=false ∧ slot g (thirdLabel g i)=some i:=by
  decide +kernel

def exactLayout : SameMarkedLayout 25 71 14 where
  six_le:=by decide
  group:=group
  base:=base
  color:=color
  donor:=donor
  third:=third
  freeLabel:=freeLabel
  freeOf:=freeOf
  alpha:=alpha
  slot:=slot
  inH:=inH
  good:=good
  targetLabel:=targetLabel
  ownLabel:=ownLabel
  donorLabel:=donorLabel
  badZeroLabel:=badZeroLabel
  badOneLabel:=badOneLabel
  thirdLabel:=thirdLabel
  base_group:=base_group
  color_ne_zero:=color_ne_zero
  donor_ne_zero:=donor_ne_zero
  third_ne_zero:=third_ne_zero
  colors_cover:=colors_cover
  free_nonbase:=free_nonbase
  free_color:=free_color
  free_left:=free_left
  free_right:=free_right
  base_slot_marked:=base_slot_marked
  target_alpha:=target_alpha
  target_read:=target_read
  own_read:=own_read
  donor_read:=donor_read
  bad_zero_read:=bad_zero_read
  bad_one_read:=bad_one_read
  third_read:=third_read

#print axioms exactLayout
end RectangularH3.FBOriginalV24.SM25
