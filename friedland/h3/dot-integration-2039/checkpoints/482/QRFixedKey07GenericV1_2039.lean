import QRLocalIntegerFactorsV2_2039
import Mathlib.LinearAlgebra.Matrix.Notation
namespace RectangularH3.FAOriginalQR2039.FixedKey07
open Matrix RectangularH3.FBOriginalV24
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
abbrev K := ZMod 1009
abbrev p : QRPairSpec2039 := ⟨13,5,⟨1,3,0⟩,⟨1,3,0⟩,false,by decide +kernel,by decide +kernel⟩
def X : Matrix (Fin 10) (Fin 13) ℤ := Matrix.of ![![848,1,2,868,898,185,828,677,741,889,88,970,163],![740,511,84,1000,270,701,393,201,746,932,288,506,263],![308,291,107,961,314,345,500,78,405,422,494,230,615],![5,310,802,304,91,926,262,976,836,903,848,472,262],![97,661,36,189,982,769,508,965,942,388,1000,163,538],![251,296,46,370,387,450,955,271,980,712,700,183,529],![422,851,543,304,911,416,174,639,431,557,819,833,101],![442,724,638,221,114,234,210,865,810,160,758,695,756],![312,273,182,430,115,220,132,558,797,990,508,412,11],![92,633,716,771,448,61,962,691,103,189,327,903,622]]
def Y : Matrix (Fin 10) (Fin 1) ℤ := Matrix.of ![![942],![69],![352],![969],![482],![276],![59],![292],![298],![174]]
def RX : Matrix (Fin 10) (Fin 13) ℤ := Matrix.of ![![171,171,1008,122,260,466,841,547,504,834,270,442,260],![757,911,521,797,921,254,544,974,876,407,270,399,881],![576,564,138,937,987,484,382,388,354,829,507,219,365],![110,763,539,898,841,602,782,51,165,25,3,215,864],![460,624,508,866,999,981,415,859,750,979,464,490,843],![827,953,135,264,517,178,703,820,872,23,434,333,198],![235,4,259,320,294,666,459,98,748,229,1004,129,385],![315,732,856,788,713,311,720,926,688,387,927,211,543],![508,708,333,179,714,882,997,727,736,866,549,405,95],![679,17,617,941,474,442,779,668,219,637,741,970,80]]
def RY : Matrix (Fin 10) (Fin 1) ℤ := Matrix.of ![![761],![954],![101],![537],![782],![286],![592],![854],![634],![971]]
def J : Matrix (Fin 2) (Fin 10) K := Matrix.of ![![157,583,963,860,112,186,757,973,1,0],![832,989,49,189,247,847,193,157,0,1]]
def F : Matrix (Fin 3) (Fin 13) K := Matrix.of ![![355,796,398,511,306,681,937,962,17,727,1,0,0],![421,811,511,220,548,193,668,326,666,962,0,1,0],![507,41,533,16,810,117,837,608,317,795,0,0,1]]
def invA : Matrix (Fin 8) (Fin 8) K := Matrix.of ![![727,413,466,305,14,719,144,779],![607,99,799,650,80,261,824,391],![641,18,524,41,919,385,233,611],![578,972,197,375,33,72,60,980],![563,127,381,897,139,332,24,553],![224,375,114,771,945,341,135,921],![0,249,80,71,457,585,418,356],![351,979,861,74,642,589,602,940]]
def invB : Matrix (Fin 10) (Fin 10) K := Matrix.of ![![1007,794,186,593,157,746,36,896,715,590],![864,856,644,588,418,105,825,242,676,1007],![996,982,312,316,14,344,718,465,733,976],![18,453,931,70,807,895,722,469,659,720],![621,595,76,757,565,622,82,751,788,268],![23,78,610,836,861,710,48,642,833,222],![721,441,494,7,561,816,890,513,790,503],![176,96,934,780,488,756,830,581,412,92],![103,221,322,197,930,745,905,368,411,503],![868,797,443,284,785,520,90,982,569,779]]
def M : Matrix (Fin 6) (Fin 6) K := Matrix.of ![![458,451,539,287,417,80],![225,480,694,309,861,980],![555,306,155,352,25,471],![103,462,863,770,897,280],![722,942,427,313,618,248],![143,233,568,917,90,319]]
def Minv : Matrix (Fin 6) (Fin 6) K := Matrix.of ![![334,260,486,120,985,113],![930,886,977,523,91,165],![161,986,682,148,857,378],![331,997,440,227,866,766],![394,134,67,0,7,391],![564,672,423,935,507,171]]

def factors : QRLocalIntegerFactors2039 p where
  X := X
  Y := Y
  RX := RX
  RY := RY
  sameX := by intro l l' h hs; cases hs
  sameY := by intro l l' j j' h h' hs; cases hs
def pick : Fin 6→QRLCorr2039 p := ![.inl (⟨0,by decide +kernel⟩,⟨0,by decide +kernel⟩),.inl (⟨1,by decide +kernel⟩,⟨0,by decide +kernel⟩),.inl (⟨2,by decide +kernel⟩,⟨0,by decide +kernel⟩),.inl (⟨3,by decide +kernel⟩,⟨0,by decide +kernel⟩),.inl (⟨4,by decide +kernel⟩,⟨0,by decide +kernel⟩),.inl (⟨5,by decide +kernel⟩,⟨0,by decide +kernel⟩)]
def pa : QRLU2039 p ↪ QRLOsrc2039 p := ⟨fun i=>⟨i.val,by change i.val<10;have h:=i.isLt;change i.val<8 at h;omega⟩,by intro i j e;apply Fin.ext;have hh:=congrArg (fun z:QRLOsrc2039 p=>z.val) e;change 0+i.val=0+j.val at hh;omega⟩
def fa : Fin 2 ↪ QRLOsrc2039 p := ⟨fun i=>⟨8+i.val,by change 8+i.val<10;have h:=i.isLt;change i.val<2 at h;omega⟩,by intro i j e;apply Fin.ext;have hh:=congrArg (fun z:QRLOsrc2039 p=>z.val) e;change 8+i.val=8+j.val at hh;omega⟩
def pb : QRLP2039 p ↪ QRLD2039 p := ⟨fun i=>⟨i.val,by change i.val<13;have h:=i.isLt;change i.val<10 at h;omega⟩,by intro i j e;apply Fin.ext;have hh:=congrArg (fun z:QRLD2039 p=>z.val) e;change 0+i.val=0+j.val at hh;omega⟩
def fb : Fin 3 ↪ QRLD2039 p := ⟨fun i=>⟨10+i.val,by change 10+i.val<13;have h:=i.isLt;change i.val<3 at h;omega⟩,by intro i j e;apply Fin.ext;have hh:=congrArg (fun z:QRLD2039 p=>z.val) e;change 10+i.val=10+j.val at hh;omega⟩

def cert : QRProjectedCertificate2039 (W:=Fin 2) (G:=Fin 3) (qrIntegerA factors) (qrIntegerB factors)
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
end RectangularH3.FAOriginalQR2039.FixedKey07
