import QRLocalIntegerFactorsV2_2039
import Mathlib.LinearAlgebra.Matrix.Notation
namespace RectangularH3.FAOriginalQR2039.FixedKey06
open Matrix RectangularH3.FBOriginalV24
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
abbrev K := ZMod 1009
abbrev p : QRPairSpec2039 := ⟨13,5,⟨1,3,0⟩,⟨1,2,0⟩,false,by decide +kernel,by decide +kernel⟩
def X : Matrix (Fin 10) (Fin 13) ℤ := Matrix.of ![![848,1,2,868,898,185,828,677,741,889,88,970,163],![740,511,84,1000,270,701,393,201,746,932,288,506,263],![308,291,107,961,314,345,500,78,405,422,494,230,615],![5,310,802,304,91,926,262,976,836,903,848,472,262],![97,661,36,189,982,769,508,965,942,388,1000,163,538],![251,296,46,370,387,450,955,271,980,712,700,183,529],![422,851,543,304,911,416,174,639,431,557,819,833,101],![442,724,638,221,114,234,210,865,810,160,758,695,756],![312,273,182,430,115,220,132,558,797,990,508,412,11],![92,633,716,771,448,61,962,691,103,189,327,903,622]]
def Y : Matrix (Fin 10) (Fin 1) ℤ := Matrix.of ![![942],![69],![352],![969],![482],![276],![59],![292],![298],![174]]
def RX : Matrix (Fin 11) (Fin 13) ℤ := Matrix.of ![![171,171,1008,122,260,466,841,547,504,834,270,442,260],![757,911,521,797,921,254,544,974,876,407,270,399,881],![576,564,138,937,987,484,382,388,354,829,507,219,365],![110,763,539,898,841,602,782,51,165,25,3,215,864],![460,624,508,866,999,981,415,859,750,979,464,490,843],![827,953,135,264,517,178,703,820,872,23,434,333,198],![235,4,259,320,294,666,459,98,748,229,1004,129,385],![315,732,856,788,713,311,720,926,688,387,927,211,543],![508,708,333,179,714,882,997,727,736,866,549,405,95],![679,17,617,941,474,442,779,668,219,637,741,970,80],![607,791,143,845,888,425,331,268,535,701,616,828,510]]
def RY : Matrix (Fin 11) (Fin 1) ℤ := Matrix.of ![![761],![954],![101],![537],![782],![286],![592],![854],![634],![971],![339]]
def J : Matrix (Fin 2) (Fin 10) K := Matrix.of ![![157,583,963,860,112,186,757,973,1,0],![832,989,49,189,247,847,193,157,0,1]]
def F : Matrix (Fin 2) (Fin 13) K := Matrix.of ![![784,795,503,950,841,301,421,403,402,415,578,1,0],![267,185,605,509,191,154,33,924,675,673,852,0,1]]
def invA : Matrix (Fin 8) (Fin 8) K := Matrix.of ![![727,413,466,305,14,719,144,779],![607,99,799,650,80,261,824,391],![641,18,524,41,919,385,233,611],![578,972,197,375,33,72,60,980],![563,127,381,897,139,332,24,553],![224,375,114,771,945,341,135,921],![0,249,80,71,457,585,418,356],![351,979,861,74,642,589,602,940]]
def invB : Matrix (Fin 11) (Fin 11) K := Matrix.of ![![368,572,75,884,817,731,771,577,79,694,200],![764,916,674,373,76,709,490,710,657,788,355],![433,109,380,165,46,435,295,315,959,76,132],![838,970,685,824,988,180,442,62,613,296,116],![467,82,324,325,563,301,676,382,900,72,244],![694,79,106,412,149,451,631,448,345,67,90],![345,263,405,813,163,504,34,739,880,850,124],![624,29,396,936,769,956,111,462,820,387,24],![404,444,938,491,567,501,753,493,559,244,899],![862,397,243,372,38,193,978,889,23,221,324],![577,461,735,282,702,672,369,367,39,184,121]]
def M : Matrix (Fin 4) (Fin 4) K := Matrix.of ![![817,272,827,426],![369,684,870,899],![234,803,672,702],![465,836,988,470]]
def Minv : Matrix (Fin 4) (Fin 4) K := Matrix.of ![![555,117,426,408],![513,121,639,979],![846,192,638,618],![708,517,175,126]]

def factors : QRLocalIntegerFactors2039 p where
  X := X
  Y := Y
  RX := RX
  RY := RY
  sameX := by intro l l' h hs; cases hs
  sameY := by intro l l' j j' h h' hs; cases hs
def pick : Fin 4→QRLCorr2039 p := ![.inl (⟨0,by decide +kernel⟩,⟨0,by decide +kernel⟩),.inl (⟨1,by decide +kernel⟩,⟨0,by decide +kernel⟩),.inl (⟨2,by decide +kernel⟩,⟨0,by decide +kernel⟩),.inl (⟨3,by decide +kernel⟩,⟨0,by decide +kernel⟩)]
def pa : QRLU2039 p ↪ QRLOsrc2039 p := ⟨fun i=>⟨i.val,by change i.val<10;have h:=i.isLt;change i.val<8 at h;omega⟩,by intro i j e;apply Fin.ext;have hh:=congrArg (fun z:QRLOsrc2039 p=>z.val) e;change 0+i.val=0+j.val at hh;omega⟩
def fa : Fin 2 ↪ QRLOsrc2039 p := ⟨fun i=>⟨8+i.val,by change 8+i.val<10;have h:=i.isLt;change i.val<2 at h;omega⟩,by intro i j e;apply Fin.ext;have hh:=congrArg (fun z:QRLOsrc2039 p=>z.val) e;change 8+i.val=8+j.val at hh;omega⟩
def pb : QRLP2039 p ↪ QRLD2039 p := ⟨fun i=>⟨i.val,by change i.val<13;have h:=i.isLt;change i.val<11 at h;omega⟩,by intro i j e;apply Fin.ext;have hh:=congrArg (fun z:QRLD2039 p=>z.val) e;change 0+i.val=0+j.val at hh;omega⟩
def fb : Fin 2 ↪ QRLD2039 p := ⟨fun i=>⟨11+i.val,by change 11+i.val<13;have h:=i.isLt;change i.val<2 at h;omega⟩,by intro i j e;apply Fin.ext;have hh:=congrArg (fun z:QRLD2039 p=>z.val) e;change 11+i.val=11+j.val at hh;omega⟩

def cert : QRProjectedCertificate2039 (W:=Fin 2) (G:=Fin 2) (qrIntegerA factors) (qrIntegerB factors)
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
end RectangularH3.FAOriginalQR2039.FixedKey06
