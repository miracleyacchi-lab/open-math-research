import FBSameMarkedLayout2039
open scoped BigOperators
namespace RectangularH3.FBOriginalV24.SM27

def groupData : Array (Nat) := #[0,0,0,0,0,1,1,1,1,1,2,2,2,2,2,3,3,3,3,3,4,4,4,4,4,4,5,5,5,5,5,6,6,6,6,6,7,7,7,7,7,8,8,8,8,8,9,9,9,9,9,9,10,10,10,10,10,11,11,11,11,11,12,12,12,12,12,13,13,13,13,13,14,14,14,14,14,14]
def baseData : Array (Nat) := #[4,9,14,19,25,30,35,40,45,51,56,61,66,71,77]
def colorData : Array (Nat) := #[1,1,1,1,1,2,2,2,2,2,3,3,3,3,3]
def donorData : Array (Nat) := #[2,2,2,2,2,3,3,3,3,3,1,1,1,1,1]
def thirdData : Array (Nat) := #[3,3,3,3,3,1,1,1,1,1,2,2,2,2,2]
def freeLabelData : Array (Array Nat) := #[#[0,26,52],#[1,27,53],#[2,28,54],#[3,29,55],#[5,31,57],#[6,32,58],#[7,33,59],#[8,34,60],#[10,36,62],#[11,37,63],#[12,38,64],#[13,39,65],#[15,41,67],#[16,42,68],#[17,43,69],#[18,44,70],#[20,46,72],#[21,47,73],#[22,48,74],#[23,49,75],#[24,50,76]]
def freeOfData : Array (Array Nat) := #[#[0,0],#[1,0],#[2,0],#[3,0],#[0,0],#[4,0],#[5,0],#[6,0],#[7,0],#[0,0],#[8,0],#[9,0],#[10,0],#[11,0],#[0,0],#[12,0],#[13,0],#[14,0],#[15,0],#[0,0],#[16,0],#[17,0],#[18,0],#[19,0],#[20,0],#[0,0],#[0,1],#[1,1],#[2,1],#[3,1],#[0,0],#[4,1],#[5,1],#[6,1],#[7,1],#[0,0],#[8,1],#[9,1],#[10,1],#[11,1],#[0,0],#[12,1],#[13,1],#[14,1],#[15,1],#[0,0],#[16,1],#[17,1],#[18,1],#[19,1],#[20,1],#[0,0],#[0,2],#[1,2],#[2,2],#[3,2],#[0,0],#[4,2],#[5,2],#[6,2],#[7,2],#[0,0],#[8,2],#[9,2],#[10,2],#[11,2],#[0,0],#[12,2],#[13,2],#[14,2],#[15,2],#[0,0],#[16,2],#[17,2],#[18,2],#[19,2],#[20,2],#[0,0]]
def alphaData : Array (Array Bool) := #[#[false,true,true,true,true,true,false,false,false,false,false,false,false,false,false],#[true,false,true,true,true,true,false,false,false,false,false,false,false,false,false],#[true,true,false,true,true,true,false,false,false,false,false,false,false,false,false],#[true,true,true,false,true,true,false,false,false,false,false,false,false,false,false],#[true,true,true,true,false,true,false,false,false,false,false,false,false,false,false],#[false,false,false,false,false,false,true,true,true,true,true,false,false,false,false],#[false,false,false,false,false,true,false,true,true,true,true,false,false,false,false],#[false,false,false,false,false,true,true,false,true,true,true,false,false,false,false],#[false,false,false,false,false,true,true,true,false,true,true,false,false,false,false],#[false,false,false,false,false,true,true,true,true,false,true,false,false,false,false],#[true,false,false,false,false,false,false,false,false,false,false,true,true,true,true],#[true,false,false,false,false,false,false,false,false,false,true,false,true,true,true],#[true,false,false,false,false,false,false,false,false,false,true,true,false,true,true],#[true,false,false,false,false,false,false,false,false,false,true,true,true,false,true],#[true,false,false,false,false,false,false,false,false,false,true,true,true,true,false]]
def slotData : Array (Array Nat) := #[#[6,7,8,9,0,10,11,12,13,1,14,15,16,17,2,18,19,20,21,3,22,23,24,25,26,4,10,11,12,13,5,14,15,16,17,5,18,19,20,21,1,22,23,24,25,2,26,3,4,27,27,27,10,11,12,13,1,14,15,16,17,2,18,19,20,21,3,22,23,24,25,4,26,5,27,27,27,27],#[10,11,12,13,1,6,7,8,9,0,14,15,16,17,2,18,19,20,21,3,22,23,24,25,26,4,10,11,12,13,5,14,15,16,17,5,18,19,20,21,1,22,23,24,25,2,26,3,4,27,27,27,10,11,12,13,1,14,15,16,17,2,18,19,20,21,3,22,23,24,25,4,26,5,27,27,27,27],#[10,11,12,13,1,14,15,16,17,2,6,7,8,9,0,18,19,20,21,3,22,23,24,25,26,4,10,11,12,13,5,14,15,16,17,5,18,19,20,21,1,22,23,24,25,2,26,3,4,27,27,27,10,11,12,13,1,14,15,16,17,2,18,19,20,21,3,22,23,24,25,4,26,5,27,27,27,27],#[10,11,12,13,1,14,15,16,17,2,18,19,20,21,3,6,7,8,9,0,22,23,24,25,26,4,10,11,12,13,5,14,15,16,17,5,18,19,20,21,1,22,23,24,25,2,26,3,4,27,27,27,10,11,12,13,1,14,15,16,17,2,18,19,20,21,3,22,23,24,25,4,26,5,27,27,27,27],#[11,12,13,14,1,15,16,17,18,2,19,20,21,22,3,23,24,25,26,4,6,7,8,9,10,0,11,12,13,14,5,15,16,17,18,5,19,20,21,22,1,23,24,25,26,2,3,4,27,27,27,27,11,12,13,14,1,15,16,17,18,2,19,20,21,22,3,23,24,25,26,4,5,27,27,27,27,27],#[10,11,12,13,1,14,15,16,17,2,18,19,20,21,3,22,23,24,25,4,26,5,27,27,27,27,6,7,8,9,0,10,11,12,13,1,14,15,16,17,2,18,19,20,21,3,22,23,24,25,26,4,10,11,12,13,5,14,15,16,17,5,18,19,20,21,1,22,23,24,25,2,26,3,4,27,27,27],#[10,11,12,13,1,14,15,16,17,2,18,19,20,21,3,22,23,24,25,4,26,5,27,27,27,27,10,11,12,13,1,6,7,8,9,0,14,15,16,17,2,18,19,20,21,3,22,23,24,25,26,4,10,11,12,13,5,14,15,16,17,5,18,19,20,21,1,22,23,24,25,2,26,3,4,27,27,27],#[10,11,12,13,1,14,15,16,17,2,18,19,20,21,3,22,23,24,25,4,26,5,27,27,27,27,10,11,12,13,1,14,15,16,17,2,6,7,8,9,0,18,19,20,21,3,22,23,24,25,26,4,10,11,12,13,5,14,15,16,17,5,18,19,20,21,1,22,23,24,25,2,26,3,4,27,27,27],#[10,11,12,13,1,14,15,16,17,2,18,19,20,21,3,22,23,24,25,4,26,5,27,27,27,27,10,11,12,13,1,14,15,16,17,2,18,19,20,21,3,6,7,8,9,0,22,23,24,25,26,4,10,11,12,13,5,14,15,16,17,5,18,19,20,21,1,22,23,24,25,2,26,3,4,27,27,27],#[11,12,13,14,1,15,16,17,18,2,19,20,21,22,3,23,24,25,26,4,5,27,27,27,27,27,11,12,13,14,1,15,16,17,18,2,19,20,21,22,3,23,24,25,26,4,6,7,8,9,10,0,11,12,13,14,5,15,16,17,18,5,19,20,21,22,1,23,24,25,26,2,3,4,27,27,27,27],#[10,11,12,13,5,14,15,16,17,5,18,19,20,21,1,22,23,24,25,2,26,3,4,27,27,27,10,11,12,13,1,14,15,16,17,2,18,19,20,21,3,22,23,24,25,4,26,5,27,27,27,27,6,7,8,9,0,10,11,12,13,1,14,15,16,17,2,18,19,20,21,3,22,23,24,25,26,4],#[10,11,12,13,5,14,15,16,17,5,18,19,20,21,1,22,23,24,25,2,26,3,4,27,27,27,10,11,12,13,1,14,15,16,17,2,18,19,20,21,3,22,23,24,25,4,26,5,27,27,27,27,10,11,12,13,1,6,7,8,9,0,14,15,16,17,2,18,19,20,21,3,22,23,24,25,26,4],#[10,11,12,13,5,14,15,16,17,5,18,19,20,21,1,22,23,24,25,2,26,3,4,27,27,27,10,11,12,13,1,14,15,16,17,2,18,19,20,21,3,22,23,24,25,4,26,5,27,27,27,27,10,11,12,13,1,14,15,16,17,2,6,7,8,9,0,18,19,20,21,3,22,23,24,25,26,4],#[10,11,12,13,5,14,15,16,17,5,18,19,20,21,1,22,23,24,25,2,26,3,4,27,27,27,10,11,12,13,1,14,15,16,17,2,18,19,20,21,3,22,23,24,25,4,26,5,27,27,27,27,10,11,12,13,1,14,15,16,17,2,18,19,20,21,3,6,7,8,9,0,22,23,24,25,26,4],#[11,12,13,14,5,15,16,17,18,5,19,20,21,22,1,23,24,25,26,2,3,4,27,27,27,27,11,12,13,14,1,15,16,17,18,2,19,20,21,22,3,23,24,25,26,4,5,27,27,27,27,27,11,12,13,14,1,15,16,17,18,2,19,20,21,22,3,23,24,25,26,4,6,7,8,9,10,0]]
def inHData : Array (Array Bool) := #[#[true,false,false,false,false,false,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],#[true,false,false,false,false,false,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],#[true,false,false,false,false,false,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],#[true,false,false,false,false,false,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],#[true,false,false,false,false,false,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],#[true,false,false,false,false,false,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],#[true,false,false,false,false,false,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],#[true,false,false,false,false,false,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],#[true,false,false,false,false,false,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],#[true,false,false,false,false,false,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],#[true,false,false,false,false,false,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],#[true,false,false,false,false,false,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],#[true,false,false,false,false,false,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],#[true,false,false,false,false,false,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],#[true,false,false,false,false,false,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]]
def goodData : Array (Array Bool) := #[#[false,true,true,true,true,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true],#[false,true,true,true,true,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true],#[false,true,true,true,true,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true],#[false,true,true,true,true,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true],#[false,true,true,true,true,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true],#[false,true,true,true,true,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true],#[false,true,true,true,true,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true],#[false,true,true,true,true,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true],#[false,true,true,true,true,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true],#[false,true,true,true,true,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true],#[false,true,true,true,true,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true],#[false,true,true,true,true,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true],#[false,true,true,true,true,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true],#[false,true,true,true,true,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true],#[false,true,true,true,true,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]]
def targetLabelData : Array (Array Nat) := #[#[4,0,0,0,0,0,0,1,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[9,0,0,0,0,0,5,6,7,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[14,0,0,0,0,0,10,11,12,13,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[19,0,0,0,0,0,15,16,17,18,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[25,0,0,0,0,0,20,21,22,23,24,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30,0,0,0,0,0,26,27,28,29,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[35,0,0,0,0,0,31,32,33,34,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[40,0,0,0,0,0,36,37,38,39,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[45,0,0,0,0,0,41,42,43,44,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[51,0,0,0,0,0,46,47,48,49,50,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[56,0,0,0,0,0,52,53,54,55,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[61,0,0,0,0,0,57,58,59,60,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[66,0,0,0,0,0,62,63,64,65,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[71,0,0,0,0,0,67,68,69,70,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[77,0,0,0,0,0,72,73,74,75,76,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def ownLabelData : Array (Array Nat) := #[#[0,9,14,19,25,0,0,0,0,0,5,6,7,8,10,11,12,13,15,16,17,18,20,21,22,23,24],#[0,4,14,19,25,0,0,0,0,0,0,1,2,3,10,11,12,13,15,16,17,18,20,21,22,23,24],#[0,4,9,19,25,0,0,0,0,0,0,1,2,3,5,6,7,8,15,16,17,18,20,21,22,23,24],#[0,4,9,14,25,0,0,0,0,0,0,1,2,3,5,6,7,8,10,11,12,13,20,21,22,23,24],#[0,4,9,14,19,0,0,0,0,0,0,0,1,2,3,5,6,7,8,10,11,12,13,15,16,17,18],#[0,35,40,45,51,0,0,0,0,0,31,32,33,34,36,37,38,39,41,42,43,44,46,47,48,49,50],#[0,30,40,45,51,0,0,0,0,0,26,27,28,29,36,37,38,39,41,42,43,44,46,47,48,49,50],#[0,30,35,45,51,0,0,0,0,0,26,27,28,29,31,32,33,34,41,42,43,44,46,47,48,49,50],#[0,30,35,40,51,0,0,0,0,0,26,27,28,29,31,32,33,34,36,37,38,39,46,47,48,49,50],#[0,30,35,40,45,0,0,0,0,0,0,26,27,28,29,31,32,33,34,36,37,38,39,41,42,43,44],#[0,61,66,71,77,0,0,0,0,0,57,58,59,60,62,63,64,65,67,68,69,70,72,73,74,75,76],#[0,56,66,71,77,0,0,0,0,0,52,53,54,55,62,63,64,65,67,68,69,70,72,73,74,75,76],#[0,56,61,71,77,0,0,0,0,0,52,53,54,55,57,58,59,60,67,68,69,70,72,73,74,75,76],#[0,56,61,66,77,0,0,0,0,0,52,53,54,55,57,58,59,60,62,63,64,65,72,73,74,75,76],#[0,56,61,66,71,0,0,0,0,0,0,52,53,54,55,57,58,59,60,62,63,64,65,67,68,69,70]]
def donorLabelData : Array (Array Nat) := #[#[0,40,45,47,48,0,0,0,0,0,26,27,28,29,31,32,33,34,36,37,38,39,41,42,43,44,46],#[0,40,45,47,48,0,0,0,0,0,26,27,28,29,31,32,33,34,36,37,38,39,41,42,43,44,46],#[0,40,45,47,48,0,0,0,0,0,26,27,28,29,31,32,33,34,36,37,38,39,41,42,43,44,46],#[0,40,45,47,48,0,0,0,0,0,26,27,28,29,31,32,33,34,36,37,38,39,41,42,43,44,46],#[0,40,45,46,47,0,0,0,0,0,0,26,27,28,29,31,32,33,34,36,37,38,39,41,42,43,44],#[0,66,71,73,74,0,0,0,0,0,52,53,54,55,57,58,59,60,62,63,64,65,67,68,69,70,72],#[0,66,71,73,74,0,0,0,0,0,52,53,54,55,57,58,59,60,62,63,64,65,67,68,69,70,72],#[0,66,71,73,74,0,0,0,0,0,52,53,54,55,57,58,59,60,62,63,64,65,67,68,69,70,72],#[0,66,71,73,74,0,0,0,0,0,52,53,54,55,57,58,59,60,62,63,64,65,67,68,69,70,72],#[0,66,71,72,73,0,0,0,0,0,0,52,53,54,55,57,58,59,60,62,63,64,65,67,68,69,70],#[0,14,19,21,22,0,0,0,0,0,0,1,2,3,5,6,7,8,10,11,12,13,15,16,17,18,20],#[0,14,19,21,22,0,0,0,0,0,0,1,2,3,5,6,7,8,10,11,12,13,15,16,17,18,20],#[0,14,19,21,22,0,0,0,0,0,0,1,2,3,5,6,7,8,10,11,12,13,15,16,17,18,20],#[0,14,19,21,22,0,0,0,0,0,0,1,2,3,5,6,7,8,10,11,12,13,15,16,17,18,20],#[0,14,19,20,21,0,0,0,0,0,0,0,1,2,3,5,6,7,8,10,11,12,13,15,16,17,18]]
def badZeroLabelData : Array (Array Nat) := #[#[0,0,0,0,0,35,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,35,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,35,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,35,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,35,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,61,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,61,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,61,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,61,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,61,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def badOneLabelData : Array (Array Nat) := #[#[0,0,0,0,0,30,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,30,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,30,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,30,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,30,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,56,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,56,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,56,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,56,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,56,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def thirdLabelData : Array (Array Nat) := #[#[0,56,61,66,71,73,0,0,0,0,52,53,54,55,57,58,59,60,62,63,64,65,67,68,69,70,72],#[0,56,61,66,71,73,0,0,0,0,52,53,54,55,57,58,59,60,62,63,64,65,67,68,69,70,72],#[0,56,61,66,71,73,0,0,0,0,52,53,54,55,57,58,59,60,62,63,64,65,67,68,69,70,72],#[0,56,61,66,71,73,0,0,0,0,52,53,54,55,57,58,59,60,62,63,64,65,67,68,69,70,72],#[0,56,61,66,71,72,0,0,0,0,0,52,53,54,55,57,58,59,60,62,63,64,65,67,68,69,70],#[0,4,9,14,19,21,0,0,0,0,0,1,2,3,5,6,7,8,10,11,12,13,15,16,17,18,20],#[0,4,9,14,19,21,0,0,0,0,0,1,2,3,5,6,7,8,10,11,12,13,15,16,17,18,20],#[0,4,9,14,19,21,0,0,0,0,0,1,2,3,5,6,7,8,10,11,12,13,15,16,17,18,20],#[0,4,9,14,19,21,0,0,0,0,0,1,2,3,5,6,7,8,10,11,12,13,15,16,17,18,20],#[0,4,9,14,19,20,0,0,0,0,0,0,1,2,3,5,6,7,8,10,11,12,13,15,16,17,18],#[0,30,35,40,45,47,0,0,0,0,26,27,28,29,31,32,33,34,36,37,38,39,41,42,43,44,46],#[0,30,35,40,45,47,0,0,0,0,26,27,28,29,31,32,33,34,36,37,38,39,41,42,43,44,46],#[0,30,35,40,45,47,0,0,0,0,26,27,28,29,31,32,33,34,36,37,38,39,41,42,43,44,46],#[0,30,35,40,45,47,0,0,0,0,26,27,28,29,31,32,33,34,36,37,38,39,41,42,43,44,46],#[0,30,35,40,45,46,0,0,0,0,0,26,27,28,29,31,32,33,34,36,37,38,39,41,42,43,44]]

def group (i:Fin 78):Fin 15:=⟨groupData[i.val]!%15,Nat.mod_lt _ (by decide)⟩
def base (i:Fin 15):Fin 78:=⟨baseData[i.val]!%78,Nat.mod_lt _ (by decide)⟩
def color (i:Fin 15):Fin 4:=⟨colorData[i.val]!%4,Nat.mod_lt _ (by decide)⟩
def donor (i:Fin 15):Fin 4:=⟨donorData[i.val]!%4,Nat.mod_lt _ (by decide)⟩
def third (i:Fin 15):Fin 4:=⟨thirdData[i.val]!%4,Nat.mod_lt _ (by decide)⟩
def freeLabel (u:SMFree 27):Fin 78:=⟨(freeLabelData[u.1.val]!)[u.2.val]!%78,Nat.mod_lt _ (by decide)⟩
def freeOf (l:Fin 78):SMFree 27:=
  (⟨(freeOfData[l.val]!)[0]!%21,Nat.mod_lt _ (by decide)⟩,
   ⟨(freeOfData[l.val]!)[1]!%3,Nat.mod_lt _ (by decide)⟩)
def alpha (g h:Fin 15):Bool:=(alphaData[g.val]!)[h.val]!
def slot (g:Fin 15) (l:Fin 78):Option (Fin 27):=
  let z:=(slotData[g.val]!)[l.val]!
  if h:z<27 then some ⟨z,h⟩ else none
def inH (g:Fin 15) (i:Fin 27):Bool:=(inHData[g.val]!)[i.val]!
def good (g:Fin 15) (i:Fin 27):Bool:=(goodData[g.val]!)[i.val]!
def targetLabel (g:Fin 15) (i:Fin 27):Fin 78:=⟨(targetLabelData[g.val]!)[i.val]!%78,Nat.mod_lt _ (by decide)⟩
def ownLabel (g:Fin 15) (i:Fin 27):Fin 78:=⟨(ownLabelData[g.val]!)[i.val]!%78,Nat.mod_lt _ (by decide)⟩
def donorLabel (g:Fin 15) (i:Fin 27):Fin 78:=⟨(donorLabelData[g.val]!)[i.val]!%78,Nat.mod_lt _ (by decide)⟩
def badZeroLabel (g:Fin 15) (i:Fin 27):Fin 78:=⟨(badZeroLabelData[g.val]!)[i.val]!%78,Nat.mod_lt _ (by decide)⟩
def badOneLabel (g:Fin 15) (i:Fin 27):Fin 78:=⟨(badOneLabelData[g.val]!)[i.val]!%78,Nat.mod_lt _ (by decide)⟩
def thirdLabel (g:Fin 15) (i:Fin 27):Fin 78:=⟨(thirdLabelData[g.val]!)[i.val]!%78,Nat.mod_lt _ (by decide)⟩
theorem base_group : ∀ g:Fin 15,group (base g)=g:=by
  decide +kernel
theorem color_ne_zero : ∀ g:Fin 15,color g≠0:=by
  decide +kernel
theorem donor_ne_zero : ∀ g:Fin 15,donor g≠0:=by
  decide +kernel
theorem third_ne_zero : ∀ g:Fin 15,third g≠0:=by
  decide +kernel
theorem colors_cover : ∀ (g:Fin 15) (b:Fin 4),b=0∨b=color g∨b=donor g∨b=third g:=by
  decide +kernel
theorem free_nonbase : ∀ u:SMFree 27,freeLabel u≠base (group (freeLabel u)):=by
  decide +kernel
theorem free_color : ∀ u:SMFree 27,(color (group (freeLabel u))).val=u.2.val+1:=by
  decide +kernel
theorem free_left : ∀ u:SMFree 27,freeOf (freeLabel u)=u:=by
  decide +kernel
theorem free_right : ∀ l:Fin 78,l≠base (group l)→freeLabel (freeOf l)=l:=by
  decide +kernel
theorem base_slot_marked : ∀ (g h:Fin 15) (i:Fin 27),slot g (base h)=some i→i.val<6:=by
  decide +kernel
theorem target_alpha : ∀ g:Fin 15,alpha g g=false:=by
  decide +kernel
theorem target_read : ∀ (g:Fin 15) (i:Fin 27),inH g i=true→group (targetLabel g i)=g ∧ slot g (targetLabel g i)=some i:=by
  decide +kernel
theorem own_read : ∀ (g:Fin 15) (i:Fin 27),inH g i=false→good g i=true→color (group (ownLabel g i))=color g ∧ alpha g (group (ownLabel g i))=true ∧ slot g (ownLabel g i)=some i:=by
  decide +kernel
theorem donor_read : ∀ (g:Fin 15) (i:Fin 27),inH g i=false→good g i=true→color (group (donorLabel g i))=donor g ∧ slot g (donorLabel g i)=some i:=by
  decide +kernel
theorem bad_zero_read : ∀ (g:Fin 15) (i:Fin 27),inH g i=false→good g i=false→color (group (badZeroLabel g i))=donor g ∧ alpha g (group (badZeroLabel g i))=false ∧ slot g (badZeroLabel g i)=some i:=by
  decide +kernel
theorem bad_one_read : ∀ (g:Fin 15) (i:Fin 27),inH g i=false→good g i=false→color (group (badOneLabel g i))=donor g ∧ alpha g (group (badOneLabel g i))=true ∧ slot g (badOneLabel g i)=some i:=by
  decide +kernel
theorem third_read : ∀ (g:Fin 15) (i:Fin 27),inH g i=false→color (group (thirdLabel g i))=third g ∧ alpha g (group (thirdLabel g i))=false ∧ slot g (thirdLabel g i)=some i:=by
  decide +kernel

def exactLayout : SameMarkedLayout 27 78 15 where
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
end RectangularH3.FBOriginalV24.SM27
