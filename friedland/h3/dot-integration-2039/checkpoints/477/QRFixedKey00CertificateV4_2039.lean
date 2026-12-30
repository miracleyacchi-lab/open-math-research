import QRLocalWitnessFromProjectedV3_2039
import Mathlib.LinearAlgebra.Matrix.Notation
namespace RectangularH3.FAOriginalQR2039.FixedKey00
open Matrix RectangularH3.FBOriginalV24
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
abbrev K := ZMod 1009
abbrev p : QRPairSpec2039 := ⟨13,5,⟨1,2,0⟩,⟨1,2,0⟩,false,by decide +kernel,by decide +kernel⟩
def X : Matrix (Fin 11) (Fin 13) ℤ := Matrix.of ![![848,1,2,868,898,185,828,677,741,889,88,970,163],![740,511,84,1000,270,701,393,201,746,932,288,506,263],![308,291,107,961,314,345,500,78,405,422,494,230,615],![5,310,802,304,91,926,262,976,836,903,848,472,262],![97,661,36,189,982,769,508,965,942,388,1000,163,538],![251,296,46,370,387,450,955,271,980,712,700,183,529],![422,851,543,304,911,416,174,639,431,557,819,833,101],![442,724,638,221,114,234,210,865,810,160,758,695,756],![312,273,182,430,115,220,132,558,797,990,508,412,11],![92,633,716,771,448,61,962,691,103,189,327,903,622],![171,171,1008,122,260,466,841,547,504,834,270,442,260]]
def Y : Matrix (Fin 11) (Fin 1) ℤ := Matrix.of ![![942],![69],![352],![969],![482],![276],![59],![292],![298],![174],![761]]
def RX : Matrix (Fin 11) (Fin 13) ℤ := Matrix.of ![![757,911,521,797,921,254,544,974,876,407,270,399,881],![576,564,138,937,987,484,382,388,354,829,507,219,365],![110,763,539,898,841,602,782,51,165,25,3,215,864],![460,624,508,866,999,981,415,859,750,979,464,490,843],![827,953,135,264,517,178,703,820,872,23,434,333,198],![235,4,259,320,294,666,459,98,748,229,1004,129,385],![315,732,856,788,713,311,720,926,688,387,927,211,543],![508,708,333,179,714,882,997,727,736,866,549,405,95],![679,17,617,941,474,442,779,668,219,637,741,970,80],![607,791,143,845,888,425,331,268,535,701,616,828,510],![534,44,101,96,849,553,482,371,250,318,581,605,520]]
def RY : Matrix (Fin 11) (Fin 1) ℤ := Matrix.of ![![954],![101],![537],![782],![286],![592],![854],![634],![971],![339],![337]]
def J : Matrix (Fin 3) (Fin 11) K := Matrix.of ![![157,583,963,860,112,186,757,973,1,0,0],![832,989,49,189,247,847,193,157,0,1,0],![504,655,795,387,536,530,157,944,0,0,1]]
def F : Matrix (Fin 2) (Fin 13) K := Matrix.of ![![749,269,367,504,947,980,153,137,474,179,888,1,0],![251,204,514,997,989,868,833,197,189,248,273,0,1]]
def invA : Matrix (Fin 8) (Fin 8) K := Matrix.of ![![727,413,466,305,14,719,144,779],![607,99,799,650,80,261,824,391],![641,18,524,41,919,385,233,611],![578,972,197,375,33,72,60,980],![563,127,381,897,139,332,24,553],![224,375,114,771,945,341,135,921],![0,249,80,71,457,585,418,356],![351,979,861,74,642,589,602,940]]
def invB : Matrix (Fin 11) (Fin 11) K := Matrix.of ![![973,857,160,557,625,85,130,684,573,727,666],![370,373,337,573,35,850,418,38,685,862,690],![436,60,795,977,101,714,362,841,258,843,73],![310,836,377,573,952,118,454,1005,41,253,49],![728,417,930,384,219,195,949,101,621,844,942],![980,581,422,112,402,293,572,520,871,375,842],![9,444,745,18,37,779,591,833,932,132,282],![687,171,971,436,200,863,729,424,957,509,987],![440,772,996,126,653,106,889,507,574,489,314],![487,694,97,0,398,400,833,692,80,442,774],![842,892,879,553,131,11,278,547,603,546,326]]
def M : Matrix (Fin 6) (Fin 6) K := Matrix.of ![![370,10,624,535,378,392],![258,172,879,586,726,484],![624,693,783,205,534,855],![95,811,191,48,295,819],![343,600,315,98,128,421],![80,24,386,923,369,817]]
def Minv : Matrix (Fin 6) (Fin 6) K := Matrix.of ![![494,647,509,453,147,492],![666,543,596,552,586,267],![426,956,593,205,591,560],![796,742,352,182,639,824],![256,258,317,412,789,859],![293,1004,338,697,992,113]]

def factors : QRLocalFactors2039 p where
  X := fun i j => (X i j:ℂ)
  Y := fun i j => (Y i j:ℂ)
  RX := fun i j => (RX i j:ℂ)
  RY := fun i j => (RY i j:ℂ)
  sameX := by intro l l' h hs; cases hs
  sameY := by intro l l' j j' h h' hs; cases hs

def A : Matrix (QRLOsrc2039 p) (QRLU2039 p) ℤ := fun i j => X i (qrlocalFreeA p j)*Y i (qrlocalFreeB p j)
def B : Matrix (QRLP2039 p) (QRLD2039 p) ℤ := fun i j =>
  if h:i.val<qrlNr p then RX ⟨i.val,h⟩ (qrlocalRecvA p j)*RY ⟨i.val,h⟩ (qrlocalRecvB p j)
  else if j.val=qrlCp p*(qrlt p).width then 1 else 0

def row (h:Fin 6) : QRLOsrc2039 p := ⟨h.val,by change h.val<11;have hh:=h.isLt;omega⟩
def pick (h:Fin 6) : QRLCorr2039 p := .inl (row h,⟨0,by decide +kernel⟩)
def v (h:Fin 6) (i:QRLOsrc2039 p) : ℤ := if i=row h then 1 else 0
def w (h:Fin 6) (j:QRLD2039 p) : ℤ := X (row h) (qrlocalRecvA p j)

def pa : QRLU2039 p ↪ QRLOsrc2039 p := ⟨fun i=>⟨i.val,by have h:=i.isLt;change i.val<8 at h;change i.val<11;omega⟩,by intro i j e; exact Fin.ext (congrArg (fun z:QRLOsrc2039 p=>z.val) e)⟩
def fa : Fin 3 ↪ QRLOsrc2039 p := ⟨fun i=>⟨8+i.val,by change 8+i.val<11;have h:=i.isLt;omega⟩,by intro i j e;apply Fin.ext;have h:=congrArg (fun z:QRLOsrc2039 p=>z.val) e;change 8+i.val=8+j.val at h;omega⟩
def pb : QRLP2039 p ↪ QRLD2039 p := ⟨fun i=>⟨i.val,by have h:=i.isLt;change i.val<11 at h;change i.val<13;omega⟩,by intro i j e;exact Fin.ext (congrArg (fun z:QRLD2039 p=>z.val) e)⟩
def fb : Fin 2 ↪ QRLD2039 p := ⟨fun i=>⟨11+i.val,by change 11+i.val<13;have h:=i.isLt;omega⟩,by intro i j e;apply Fin.ext;have h:=congrArg (fun z:QRLD2039 p=>z.val) e;change 11+i.val=11+j.val at h;omega⟩

-- Each obligation is the exact fixed finite algebra, not a numeric rank assertion.
def cert : QRProjectedCertificate2039 (W:=Fin 3) (G:=Fin 2) A B v w where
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
  entries := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  cinv := by decide +kernel
#print axioms cert
end
end RectangularH3.FAOriginalQR2039.FixedKey00
