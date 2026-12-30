import QRLocalIntegerFactorsV2_2039
import Mathlib.LinearAlgebra.Matrix.Notation
namespace RectangularH3.FAOriginalQR2039.FixedKey02
open Matrix RectangularH3.FBOriginalV24
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
abbrev K := ZMod 1009
abbrev p : QRPairSpec2039 := ⟨13,5,⟨1,2,0⟩,⟨1,3,0⟩,false,by decide +kernel,by decide +kernel⟩
def X : Matrix (Fin 11) (Fin 13) ℤ := Matrix.of ![![848,1,2,868,898,185,828,677,741,889,88,970,163],![740,511,84,1000,270,701,393,201,746,932,288,506,263],![308,291,107,961,314,345,500,78,405,422,494,230,615],![5,310,802,304,91,926,262,976,836,903,848,472,262],![97,661,36,189,982,769,508,965,942,388,1000,163,538],![251,296,46,370,387,450,955,271,980,712,700,183,529],![422,851,543,304,911,416,174,639,431,557,819,833,101],![442,724,638,221,114,234,210,865,810,160,758,695,756],![312,273,182,430,115,220,132,558,797,990,508,412,11],![92,633,716,771,448,61,962,691,103,189,327,903,622],![171,171,1008,122,260,466,841,547,504,834,270,442,260]]
def Y : Matrix (Fin 11) (Fin 1) ℤ := Matrix.of ![![942],![69],![352],![969],![482],![276],![59],![292],![298],![174],![761]]
def RX : Matrix (Fin 10) (Fin 13) ℤ := Matrix.of ![![757,911,521,797,921,254,544,974,876,407,270,399,881],![576,564,138,937,987,484,382,388,354,829,507,219,365],![110,763,539,898,841,602,782,51,165,25,3,215,864],![460,624,508,866,999,981,415,859,750,979,464,490,843],![827,953,135,264,517,178,703,820,872,23,434,333,198],![235,4,259,320,294,666,459,98,748,229,1004,129,385],![315,732,856,788,713,311,720,926,688,387,927,211,543],![508,708,333,179,714,882,997,727,736,866,549,405,95],![679,17,617,941,474,442,779,668,219,637,741,970,80],![607,791,143,845,888,425,331,268,535,701,616,828,510]]
def RY : Matrix (Fin 10) (Fin 1) ℤ := Matrix.of ![![954],![101],![537],![782],![286],![592],![854],![634],![971],![339]]
def J : Matrix (Fin 3) (Fin 11) K := Matrix.of ![![157,583,963,860,112,186,757,973,1,0,0],![832,989,49,189,247,847,193,157,0,1,0],![504,655,795,387,536,530,157,944,0,0,1]]
def F : Matrix (Fin 3) (Fin 13) K := Matrix.of ![![244,467,631,630,443,715,917,240,853,175,1,0,0],![3,272,34,50,64,721,120,925,769,165,0,1,0],![233,856,790,537,121,410,724,262,399,905,0,0,1]]
def invA : Matrix (Fin 8) (Fin 8) K := Matrix.of ![![727,413,466,305,14,719,144,779],![607,99,799,650,80,261,824,391],![641,18,524,41,919,385,233,611],![578,972,197,375,33,72,60,980],![563,127,381,897,139,332,24,553],![224,375,114,771,945,341,135,921],![0,249,80,71,457,585,418,356],![351,979,861,74,642,589,602,940]]
def invB : Matrix (Fin 10) (Fin 10) K := Matrix.of ![![918,607,667,721,215,143,862,266,542,212],![513,14,835,752,92,901,331,923,362,183],![786,275,137,392,50,987,15,474,547,176],![462,151,737,982,434,398,926,344,622,759],![932,427,829,216,639,677,839,37,259,461],![359,877,863,386,726,636,343,240,44,339],![822,929,387,951,227,949,301,756,528,223],![1,355,727,170,865,449,723,659,552,323],![508,439,626,70,793,603,516,822,117,25],![314,458,59,736,576,931,402,588,753,198]]
def M : Matrix (Fin 9) (Fin 9) K := Matrix.of ![![464,10,472,608,535,27,834,392,744],![745,602,605,485,33,360,8,685,318],![164,288,317,264,439,781,412,945,378],![129,569,909,886,443,330,613,811,964],![914,956,301,304,775,853,194,395,936],![654,512,75,179,856,488,822,949,409],![499,494,386,799,975,337,582,469,248],![97,55,614,614,629,69,35,800,492],![168,438,937,0,0,0,0,0,0]]
def Minv : Matrix (Fin 9) (Fin 9) K := Matrix.of ![![484,218,120,458,313,145,387,272,885],![123,406,914,736,733,474,657,107,484],![280,456,627,501,733,363,107,697,651],![616,109,337,870,78,37,505,40,949],![381,789,454,872,662,622,443,33,810],![778,739,842,386,847,846,453,790,209],![86,890,726,471,681,584,191,588,809],![767,371,372,431,158,577,75,768,497],![266,389,97,887,933,83,780,797,198]]

def factors : QRLocalIntegerFactors2039 p where
  X := X
  Y := Y
  RX := RX
  RY := RY
  sameX := by intro l l' h hs; cases hs
  sameY := by intro l l' j j' h h' hs; cases hs
def pick : Fin 9→QRLCorr2039 p := ![.inl (⟨0,by decide +kernel⟩,⟨0,by decide +kernel⟩),.inl (⟨1,by decide +kernel⟩,⟨0,by decide +kernel⟩),.inl (⟨2,by decide +kernel⟩,⟨0,by decide +kernel⟩),.inl (⟨3,by decide +kernel⟩,⟨0,by decide +kernel⟩),.inl (⟨4,by decide +kernel⟩,⟨0,by decide +kernel⟩),.inl (⟨5,by decide +kernel⟩,⟨0,by decide +kernel⟩),.inl (⟨6,by decide +kernel⟩,⟨0,by decide +kernel⟩),.inl (⟨7,by decide +kernel⟩,⟨0,by decide +kernel⟩),.inl (⟨8,by decide +kernel⟩,⟨0,by decide +kernel⟩)]
def pa : QRLU2039 p ↪ QRLOsrc2039 p := ⟨fun i=>⟨i.val,by change i.val<11;have h:=i.isLt;change i.val<8 at h;omega⟩,by intro i j e;apply Fin.ext;have hh:=congrArg (fun z:QRLOsrc2039 p=>z.val) e;change 0+i.val=0+j.val at hh;omega⟩
def fa : Fin 3 ↪ QRLOsrc2039 p := ⟨fun i=>⟨8+i.val,by change 8+i.val<11;have h:=i.isLt;change i.val<3 at h;omega⟩,by intro i j e;apply Fin.ext;have hh:=congrArg (fun z:QRLOsrc2039 p=>z.val) e;change 8+i.val=8+j.val at hh;omega⟩
def pb : QRLP2039 p ↪ QRLD2039 p := ⟨fun i=>⟨i.val,by change i.val<13;have h:=i.isLt;change i.val<10 at h;omega⟩,by intro i j e;apply Fin.ext;have hh:=congrArg (fun z:QRLD2039 p=>z.val) e;change 0+i.val=0+j.val at hh;omega⟩
def fb : Fin 3 ↪ QRLD2039 p := ⟨fun i=>⟨10+i.val,by change 10+i.val<13;have h:=i.isLt;change i.val<3 at h;omega⟩,by intro i j e;apply Fin.ext;have hh:=congrArg (fun z:QRLD2039 p=>z.val) e;change 10+i.val=10+j.val at hh;omega⟩

def cert : QRProjectedCertificate2039 (W:=Fin 3) (G:=Fin 3) (qrIntegerA factors) (qrIntegerB factors)
    (fun h=>qrIntegerV factors (pick h)) (fun h=>qrIntegerW factors (pick h)) where
  J := J
  F := F
  pA := pa
  fA := fa
  pB := pb
  fB := fb
  coverA := by decide +kernel
  coverB := by decide +kernel
  annA := by decide +kernel
  annB := by decide +kernel
  idA := by decide +kernel
  idB := by decide +kernel
  invA := invA
  invB := invB
  pivA := by decide +kernel
  pivB := by decide +kernel
  flatten := finProdFinEquiv
  Cproj := M
  Cinv := Minv
  entries := by intro i j; fin_cases i <;> fin_cases j <;> decide +kernel
  cinv := by decide +kernel

theorem localWitness : QRLocalWitness2039 p := qr_integer_localWitness2039 factors pick cert
#print axioms cert
#print axioms localWitness
end
end RectangularH3.FAOriginalQR2039.FixedKey02
