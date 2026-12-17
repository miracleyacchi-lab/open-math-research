import CrossCommutator
open scoped BigOperators
open Matrix
namespace ResearchVerification.Friedland.Submission.CrossCommutator
def lcg (seed : ℕ) : ℕ → ℕ
  | 0 => seed
  | i+1 => (1664525*lcg seed i + 1013904223) % (2^32)
def draw (seed i : ℕ) : ℕ := ((lcg seed (i+1))/256)%1009
local instance prime1009 : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
theorem val_eq {x y : ZMod 1009} (h : x.val=y.val) : x=y := by
  calc
    x = (x.val : ZMod 1009) := (ZMod.natCast_zmod_val x).symm
    _ = (y.val : ZMod 1009) := congrArg (fun n : ℕ => (n : ZMod 1009)) h
    _ = y := ZMod.natCast_zmod_val y

namespace Pilot8_33_0_1
abbrev I := Fin 8
abbrev F := ZMod 1009
def mat (A : Array ℕ) : Matrix I I F := fun i j => (A[i.val*8+j.val]?.getD 0 : F)
def vec (A : Array ℕ) : I → F := fun i => (A[i.val]?.getD 0 : F)
def Xb := mat #[755,303,535,880,747,513,861,987,256,942,405,84,369,516,738,883,697,89,21,450,471,707,572,695,212,531,744,61,266,12,88,573,767,581,245,169,401,360,948,48,774,934,135,473,330,177,728,888,752,948,417,331,313,924,110,31,804,874,260,283,172,401,249,647]
def Xc := mat #[336,6,871,865,249,14,908,305,378,253,816,304,645,522,147,295,668,62,679,434,980,433,652,647,961,988,607,120,177,182,787,815,315,838,865,8,45,368,469,1003,536,162,845,932,109,638,405,663,915,404,528,217,317,150,121,941,328,485,77,727,93,43,108,231]
def y0 := vec #[848,909,166,213,395,818,105,564]
def y1 := vec #[823,915,710,462,725,359,47,543]
def z0 := vec #[317,699,216,160,652,855,313,565]
def z1 := vec #[133,125,140,255,580,637,715,90]
def P0 : Matrix I I F := fun i j => y0 i * Xb i j
def P1 : Matrix I I F := fun i j => y1 i * Xb i j
def Q0 : Matrix I I F := fun i j => z0 i * Xc i j
def Q1 : Matrix I I F := fun i j => z1 i * Xc i j
def L := mat #[247,399,371,138,766,786,456,988,478,88,891,46,72,731,704,367,686,237,941,784,28,999,572,132,356,348,82,127,881,678,73,522,6,780,794,588,489,357,987,659,460,596,807,138,36,149,865,602,573,336,344,733,676,150,501,770,356,796,610,344,375,767,27,631]
def M := mat #[994,119,170,532,348,399,902,306,507,800,145,668,151,586,712,329,534,168,149,761,266,397,798,958,675,952,805,711,837,679,905,315,500,898,296,20,115,324,636,495,844,762,31,619,482,968,376,881,913,469,517,955,935,702,342,352,342,186,73,918,121,803,115,430]
def A := mat #[661,102,387,135,846,229,952,720,475,426,346,25,550,868,518,456,441,583,106,595,99,432,954,625,573,510,588,44,396,397,471,593,463,169,728,229,361,761,950,956,638,611,295,329,576,322,963,892,602,276,352,542,145,786,467,853,933,681,474,63,686,111,890,835]
def B := mat #[837,733,458,265,123,649,827,600,516,723,623,994,878,211,435,534,259,859,362,98,760,623,956,339,894,89,501,344,44,298,261,20,225,560,692,190,195,780,828,766,549,958,682,5,261,302,476,783,136,599,140,354,705,320,837,497,113,810,937,572,233,513,485,73]
def N := mat #[41,466,413,281,867,228,83,692,257,64,726,142,666,859,101,432,935,324,273,984,248,809,920,172,583,318,844,80,235,785,737,320,856,553,427,110,606,349,806,82,547,322,285,233,109,275,205,323,291,338,543,656,932,801,117,290,421,637,741,420,464,276,408,507]
def s : F := 0
def t : F := 0
def base (b j : ℕ) := 2*1*3+((b%2)*8+j)*(8+2*(3+2))
def sourceX (b : ℕ) (i j : I) : F :=
  (((1+draw 173 (b*8+j.val)%1008)*draw 20342434 (base b i.val+j.val) : ℕ) : F)
def sourceY (b d : ℕ) (i : I) : F := (draw 20342434 (base b i.val+8+d) : F)
def sourceZ (b d : ℕ) (i : I) : F := (draw 20342434 (base b i.val+8+(3+2)+d) : F)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem source_exact : (∀ i j, Xb i j=sourceX 0 i j ∧ Xc i j=sourceX 1 i j) ∧
    (∀ i, y0 i=sourceY 0 0 i ∧ y1 i=sourceY 0 1 i ∧
          z0 i=sourceZ 1 0 i ∧ z1 i=sourceZ 1 1 i) := by
  have hx : ∀ i j : Fin 8, (Xb i j).val=(sourceX 0 i j).val ∧
      (Xc i j).val=(sourceX 1 i j).val := by decide +kernel
  have hy : ∀ i : Fin 8, (y0 i).val=(sourceY 0 0 i).val ∧
      (y1 i).val=(sourceY 0 1 i).val ∧
      (z0 i).val=(sourceZ 1 0 i).val ∧ (z1 i).val=(sourceZ 1 1 i).val := by decide +kernel
  exact ⟨fun i j => ⟨val_eq (hx i j).1,val_eq (hx i j).2⟩,
    fun i => ⟨val_eq (hy i).1,val_eq (hy i).2.1,val_eq (hy i).2.2.1,val_eq (hy i).2.2.2⟩⟩


set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leftL : L*(P0+s • P1) = (1 : Matrix I I F) := by
  have h : ∀ i j : Fin 8, ((L*(P0+s • P1)) i j).val = (((1 : Matrix I I F)) i j).val := by decide +kernel
  ext i j
  exact val_eq (h i j)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leftM : M*(Q0+t • Q1) = (1 : Matrix I I F) := by
  have h : ∀ i j : Fin 8, ((M*(Q0+t • Q1)) i j).val = (((1 : Matrix I I F)) i j).val := by decide +kernel
  ext i j
  exact val_eq (h i j)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem normA : L*P1=A := by
  have h : ∀ i j : Fin 8, ((L*P1) i j).val = ((A) i j).val := by decide +kernel
  ext i j
  exact val_eq (h i j)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem normB : M*Q1=B := by
  have h : ∀ i j : Fin 8, ((M*Q1) i j).val = ((B) i j).val := by decide +kernel
  ext i j
  exact val_eq (h i j)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leftN : N*(A*B-B*A) = (1 : Matrix I I F) := by
  have h : ∀ i j : Fin 8, ((N*(A*B-B*A)) i j).val = (((1 : Matrix I I F)) i j).val := by decide +kernel
  ext i j
  exact val_eq (h i j)

theorem pilot_kernel (f00 f01 f10 f11 : I → F)
    (hb0 : (fun i => sourceY 0 0 i * ∑ j, sourceX 0 i j * f00 j +
      sourceY 0 1 i * ∑ j, sourceX 0 i j * f10 j) = 0)
    (hb1 : (fun i => sourceY 0 0 i * ∑ j, sourceX 0 i j * f01 j +
      sourceY 0 1 i * ∑ j, sourceX 0 i j * f11 j) = 0)
    (hc0 : (fun i => sourceZ 1 0 i * ∑ j, sourceX 1 i j * f00 j +
      sourceZ 1 1 i * ∑ j, sourceX 1 i j * f01 j) = 0)
    (hc1 : (fun i => sourceZ 1 0 i * ∑ j, sourceX 1 i j * f10 j +
      sourceZ 1 1 i * ∑ j, sourceX 1 i j * f11 j) = 0) :
    f00=0 ∧ f01=0 ∧ f10=0 ∧ f11=0 := by
  obtain ⟨hx,hy⟩ := source_exact
  have hb (u v : I → F)
      (hh : (fun i => sourceY 0 0 i * ∑ j, sourceX 0 i j * u j +
        sourceY 0 1 i * ∑ j, sourceX 0 i j * v j)=0) :
      P0.mulVec u+P1.mulVec v=0 := by
    funext i
    have hi := congrFun hh i
    simpa only [Pi.add_apply,Pi.zero_apply,P0,P1,Matrix.mulVec,dotProduct,
      (hy i).1,(hy i).2.1,fun i j => (hx i j).1,Finset.mul_sum,mul_assoc] using hi
  have hc (u v : I → F)
      (hh : (fun i => sourceZ 1 0 i * ∑ j, sourceX 1 i j * u j +
        sourceZ 1 1 i * ∑ j, sourceX 1 i j * v j)=0) :
      Q0.mulVec u+Q1.mulVec v=0 := by
    funext i
    have hi := congrFun hh i
    simpa only [Pi.add_apply,Pi.zero_apply,Q0,Q1,Matrix.mulVec,dotProduct,
      (hy i).2.2.1,(hy i).2.2.2,fun i j => (hx i j).2,Finset.mul_sum,mul_assoc] using hi
  apply matrix_cross_kernel P0 P1 Q0 Q1 L M s t leftL leftM _
    f00 f01 f10 f11 (hb _ _ hb0) (hb _ _ hb1) (hc _ _ hc0) (hc _ _ hc1)
  intro v hv
  rw [normA,normB] at hv
  exact kernel_of_left_inverse _ N leftN v hv
end Pilot8_33_0_1

namespace Pilot9_70_0_2
abbrev I := Fin 9
abbrev F := ZMod 1009
def mat (A : Array ℕ) : Matrix I I F := fun i j => (A[i.val*9+j.val]?.getD 0 : F)
def vec (A : Array ℕ) : I → F := fun i => (A[i.val]?.getD 0 : F)
def Xb := mat #[103,213,645,150,251,625,465,450,12,338,825,629,702,2,802,249,711,115,685,745,256,38,299,652,759,362,485,130,19,91,823,416,502,685,821,261,36,809,58,125,439,532,162,371,165,20,275,432,392,314,65,247,252,611,776,300,497,121,969,183,514,385,744,765,347,128,107,845,859,382,801,581,383,478,450,365,854,729,308,506,461]
def Xc := mat #[482,701,729,612,266,347,917,499,642,964,590,345,451,552,430,683,857,399,950,167,886,526,657,569,24,732,849,947,284,727,96,960,818,163,32,883,708,544,736,783,338,768,432,914,454,49,150,671,682,817,29,659,738,465,692,236,598,534,762,601,493,429,91,995,934,92,961,135,296,396,320,276,583,857,396,616,459,125,844,517,137]
def y0 := vec #[458,302,971,110,700,934,718,464,680]
def y1 := vec #[265,291,144,984,145,658,221,735,830]
def z0 := vec #[396,597,526,294,414,30,0,473,286]
def z1 := vec #[220,780,741,969,362,210,71,878,925]
def P0 : Matrix I I F := fun i j => y0 i * Xb i j
def P1 : Matrix I I F := fun i j => y1 i * Xb i j
def Q0 : Matrix I I F := fun i j => z0 i * Xc i j
def Q1 : Matrix I I F := fun i j => z1 i * Xc i j
def L := mat #[730,97,164,272,443,778,30,598,273,379,15,228,360,617,803,547,982,196,272,149,985,9,860,232,787,24,957,145,285,77,193,936,9,326,486,478,102,972,456,46,533,118,946,994,147,93,425,40,949,126,64,330,838,671,714,581,96,506,394,872,552,350,301,75,162,533,879,38,488,909,960,64,684,274,913,614,628,498,705,191,124]
def M := mat #[355,352,670,470,11,725,611,144,704,840,47,20,474,539,552,813,505,331,248,597,38,208,502,753,333,937,96,669,101,344,214,170,637,357,527,153,57,138,119,29,787,713,269,610,361,58,704,236,182,116,920,60,587,481,539,292,844,96,436,94,712,437,129,574,971,528,843,238,749,171,132,1002,100,147,354,262,302,914,330,221,662]
def A := mat #[944,483,894,140,439,285,19,775,418,977,686,895,783,682,199,459,718,496,331,323,267,463,137,905,523,237,62,334,193,1,617,824,772,549,75,864,656,66,854,322,249,315,285,904,622,384,774,724,406,531,759,138,71,75,401,616,972,763,184,600,806,601,999,154,334,824,616,19,283,475,900,383,21,117,913,13,420,277,919,49,870]
def B := mat #[856,588,129,915,791,346,291,213,808,102,342,613,547,440,296,745,299,105,303,538,168,46,465,848,26,573,831,948,299,752,684,231,895,50,305,573,205,496,960,398,324,270,916,1002,551,825,933,805,638,505,165,650,546,904,398,768,264,702,277,618,52,810,880,339,965,421,592,671,323,552,359,454,739,466,773,560,215,403,718,300,56]
def N := mat #[335,940,693,568,169,306,404,707,938,88,289,84,566,298,304,110,861,718,203,244,117,59,983,681,619,869,890,101,308,444,147,411,504,246,819,143,237,31,155,415,382,807,408,692,492,237,169,77,173,815,408,853,283,884,798,301,473,100,65,545,389,350,935,438,648,672,321,196,68,51,783,398,401,1006,125,431,931,7,472,669,973]
def s : F := 0
def t : F := 1
def base (b j : ℕ) := 2*3*4+((b%5)*9+j)*(9+2*(4+2))
def sourceX (b : ℕ) (i j : I) : F :=
  (((1+draw 173 (b*9+j.val)%1008)*draw 252336583 (base b i.val+j.val) : ℕ) : F)
def sourceY (b d : ℕ) (i : I) : F := (draw 252336583 (base b i.val+9+d) : F)
def sourceZ (b d : ℕ) (i : I) : F := (draw 252336583 (base b i.val+9+(4+2)+d) : F)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem source_exact : (∀ i j, Xb i j=sourceX 0 i j ∧ Xc i j=sourceX 2 i j) ∧
    (∀ i, y0 i=sourceY 0 0 i ∧ y1 i=sourceY 0 1 i ∧
          z0 i=sourceZ 2 0 i ∧ z1 i=sourceZ 2 1 i) := by
  have hx : ∀ i j : Fin 9, (Xb i j).val=(sourceX 0 i j).val ∧
      (Xc i j).val=(sourceX 2 i j).val := by decide +kernel
  have hy : ∀ i : Fin 9, (y0 i).val=(sourceY 0 0 i).val ∧
      (y1 i).val=(sourceY 0 1 i).val ∧
      (z0 i).val=(sourceZ 2 0 i).val ∧ (z1 i).val=(sourceZ 2 1 i).val := by decide +kernel
  exact ⟨fun i j => ⟨val_eq (hx i j).1,val_eq (hx i j).2⟩,
    fun i => ⟨val_eq (hy i).1,val_eq (hy i).2.1,val_eq (hy i).2.2.1,val_eq (hy i).2.2.2⟩⟩


set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leftL : L*(P0+s • P1) = (1 : Matrix I I F) := by
  have h : ∀ i j : Fin 9, ((L*(P0+s • P1)) i j).val = (((1 : Matrix I I F)) i j).val := by decide +kernel
  ext i j
  exact val_eq (h i j)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leftM : M*(Q0+t • Q1) = (1 : Matrix I I F) := by
  have h : ∀ i j : Fin 9, ((M*(Q0+t • Q1)) i j).val = (((1 : Matrix I I F)) i j).val := by decide +kernel
  ext i j
  exact val_eq (h i j)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem normA : L*P1=A := by
  have h : ∀ i j : Fin 9, ((L*P1) i j).val = ((A) i j).val := by decide +kernel
  ext i j
  exact val_eq (h i j)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem normB : M*Q1=B := by
  have h : ∀ i j : Fin 9, ((M*Q1) i j).val = ((B) i j).val := by decide +kernel
  ext i j
  exact val_eq (h i j)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leftN : N*(A*B-B*A) = (1 : Matrix I I F) := by
  have h : ∀ i j : Fin 9, ((N*(A*B-B*A)) i j).val = (((1 : Matrix I I F)) i j).val := by decide +kernel
  ext i j
  exact val_eq (h i j)

theorem pilot_kernel (f00 f01 f10 f11 : I → F)
    (hb0 : (fun i => sourceY 0 0 i * ∑ j, sourceX 0 i j * f00 j +
      sourceY 0 1 i * ∑ j, sourceX 0 i j * f10 j) = 0)
    (hb1 : (fun i => sourceY 0 0 i * ∑ j, sourceX 0 i j * f01 j +
      sourceY 0 1 i * ∑ j, sourceX 0 i j * f11 j) = 0)
    (hc0 : (fun i => sourceZ 2 0 i * ∑ j, sourceX 2 i j * f00 j +
      sourceZ 2 1 i * ∑ j, sourceX 2 i j * f01 j) = 0)
    (hc1 : (fun i => sourceZ 2 0 i * ∑ j, sourceX 2 i j * f10 j +
      sourceZ 2 1 i * ∑ j, sourceX 2 i j * f11 j) = 0) :
    f00=0 ∧ f01=0 ∧ f10=0 ∧ f11=0 := by
  obtain ⟨hx,hy⟩ := source_exact
  have hb (u v : I → F)
      (hh : (fun i => sourceY 0 0 i * ∑ j, sourceX 0 i j * u j +
        sourceY 0 1 i * ∑ j, sourceX 0 i j * v j)=0) :
      P0.mulVec u+P1.mulVec v=0 := by
    funext i
    have hi := congrFun hh i
    simpa only [Pi.add_apply,Pi.zero_apply,P0,P1,Matrix.mulVec,dotProduct,
      (hy i).1,(hy i).2.1,fun i j => (hx i j).1,Finset.mul_sum,mul_assoc] using hi
  have hc (u v : I → F)
      (hh : (fun i => sourceZ 2 0 i * ∑ j, sourceX 2 i j * u j +
        sourceZ 2 1 i * ∑ j, sourceX 2 i j * v j)=0) :
      Q0.mulVec u+Q1.mulVec v=0 := by
    funext i
    have hi := congrFun hh i
    simpa only [Pi.add_apply,Pi.zero_apply,Q0,Q1,Matrix.mulVec,dotProduct,
      (hy i).2.2.1,(hy i).2.2.2,fun i j => (hx i j).2,Finset.mul_sum,mul_assoc] using hi
  apply matrix_cross_kernel P0 P1 Q0 Q1 L M s t leftL leftM _
    f00 f01 f10 f11 (hb _ _ hb0) (hb _ _ hb1) (hc _ _ hc0) (hc _ _ hc1)
  intro v hv
  rw [normA,normB] at hv
  exact kernel_of_left_inverse _ N leftN v hv
end Pilot9_70_0_2

end ResearchVerification.Friedland.Submission.CrossCommutator
