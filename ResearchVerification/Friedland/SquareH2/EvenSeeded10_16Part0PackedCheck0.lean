import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16FastLayout
import ResearchVerification.Friedland.SquareH2.PackedRowDigits1009
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part0PackedData

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part0
open Matrix PackedRectangular1009
open EvenSeededReduced EvenReducedCertificate

/-! Pilot: check actual row digits in eight bounded chunks, then pack the
small digits. Traverse the already stored inverse-product codes as a list
instead of recursively rebuilding dependent Fin-indexed lookup closures.
No coefficient, selected column, or public certificate proposition changes. -/
private def chunkIndex (b : Fin 8) (k : Fin 16) : Fin 128 :=
  ⟨16*b.val+k.val,by have hb := b.isLt; have hk := k.isLt; omega⟩

private theorem chunked_eq (f g : Fin 128 → ℕ)
    (h : ∀ b : Fin 8,∀ k : Fin 16,f (chunkIndex b k)=g (chunkIndex b k)) : f=g := by
  funext j
  let b : Fin 8 := ⟨j.val/16,by have hj := j.isLt; omega⟩
  let k : Fin 16 := ⟨j.val%16,Nat.mod_lt _ (by decide)⟩
  have he : chunkIndex b k=j := by
    apply Fin.ext
    change 16*(j.val/16)+j.val%16=j.val
    omega
  simpa only [he] using h b k

private theorem code_of_chunks (c : ℕ) (f g : Fin 128 → ℕ)
    (hc : c=PackedProduct.packNat (base 128) g)
    (h : ∀ b : Fin 8,∀ k : Fin 16,f (chunkIndex b k)=g (chunkIndex b k)) :
    c=PackedProduct.packNat (base 128) f := by
  rw [chunked_eq f g h]
  exact hc

private def dotList (b : ℕ) : List ℕ → ℕ → ℕ
  | [],_ => 0
  | u::us,v => (v%b)*u+dotList b us (v/b)

private theorem dotList_eq (b n v : ℕ) (u : Fin n → ℕ) :
    dotList b (List.ofFn u) v=PackedRowDigits1009.dotDigits b n v u := by
  induction n generalizing v with
  | zero => simp [dotList,PackedRowDigits1009.dotDigits]
  | succ n ih =>
    rw [List.ofFn_succ,dotList,PackedRowDigits1009.dotDigits,ih]

private theorem ofFn_getD (n : ℕ) (a : Array ℕ) (hs : a.size=n) :
    List.ofFn (fun i : Fin n => a[i.val]?.getD 0)=a.toList := by
  apply List.ext_getElem
  · simpa only [List.length_ofFn] using hs.symm
  · intro i hi _
    have hi' : i<n := by simpa only [List.length_ofFn] using hi
    have hsize : i<a.size := by simpa only [hs] using hi'
    rw [List.getElem_ofFn,Array.getElem_toList]
    simp [getElem?_def,hsize]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem code_list : List.ofFn code=codes.toList :=
  ofFn_getD 128 codes (by decide +kernel)

private def digits0 : Array ℕ := #[861,918,107,494,443,511,641,253,624,820,67,17,939,516,746,370,488,900,738,880,809,177,690,913,859,385,13,937,662,857,844,681,758,207,311,606,994,543,304,800,576,136,838,559,19,523,893,332,6,198,898,549,372,412,32,806,399,451,857,848,881,0,194,0,38,0,100,0,588,233,221,325,132,16,109,286,760,811,239,366,573,0,850,0,697,0,719,0,147,815,812,838,33,4,784,576,190,455,312,596,900,0,717,0,931,0,432,0,37,212,829,863,276,859,870,598,947,595,408,857,556,0,860,0,907,0,953,0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code0 : code (0 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 0 j).val) := by
  unfold A
  rw [layout_eq]
  apply code_of_chunks (g := fun j => digits0[j.val]?.getD 0)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod0 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 0 := by
  unfold rowCheck V
  rw [PackedRowDigits1009.rowSum_eq,← dotList_eq,code_list]
  decide +kernel

private def digits1 : Array ℕ := #[431,226,617,221,257,308,698,703,707,757,71,709,233,876,570,178,711,326,765,292,817,508,994,845,724,691,498,198,1003,142,977,121,212,364,458,97,314,977,1002,58,158,633,170,177,851,376,839,832,933,400,283,790,961,34,692,321,320,437,726,273,961,0,127,0,753,0,968,0,633,492,338,669,506,62,609,526,999,144,671,23,506,0,469,0,8,0,222,0,623,226,508,295,659,332,169,701,988,706,501,351,659,0,884,0,824,0,668,0,558,515,604,891,140,69,336,325,412,323,405,465,140,0,50,0,74,0,540,0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code1 : code (1 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 1 j).val) := by
  unfold A
  rw [layout_eq]
  apply code_of_chunks (g := fun j => digits1[j.val]?.getD 0)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod1 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 1 := by
  unfold rowCheck V
  rw [PackedRowDigits1009.rowSum_eq,← dotList_eq,code_list]
  decide +kernel

private def digits2 : Array ℕ := #[426,334,946,279,871,645,262,137,454,247,615,880,719,829,185,478,504,452,96,728,151,720,269,106,551,342,153,908,919,640,127,879,697,537,373,222,245,500,383,466,894,33,891,955,293,495,248,199,4,195,5,581,285,560,725,86,304,241,673,614,681,0,875,0,418,0,311,0,570,40,208,559,757,89,899,147,942,541,552,721,683,0,76,0,34,0,426,0,969,68,959,244,177,454,822,149,996,617,333,923,253,0,331,0,865,0,926,0,717,900,644,974,384,489,552,785,6,569,312,583,737,0,701,0,765,0,504,0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code2 : code (2 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 2 j).val) := by
  unfold A
  rw [layout_eq]
  apply code_of_chunks (g := fun j => digits2[j.val]?.getD 0)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod2 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 2 := by
  unfold rowCheck V
  rw [PackedRowDigits1009.rowSum_eq,← dotList_eq,code_list]
  decide +kernel

private def digits3 : Array ℕ := #[864,862,765,510,566,205,354,236,859,509,687,458,453,501,811,877,528,751,972,648,248,154,640,763,64,886,393,262,666,202,905,267,996,293,1008,672,730,79,289,529,172,237,867,578,367,887,882,588,343,965,922,23,488,869,623,323,831,305,364,71,259,0,527,0,408,0,272,0,420,255,573,440,474,261,907,169,894,44,734,437,173,0,913,0,479,0,992,0,434,768,693,791,288,976,500,141,722,180,893,687,616,0,708,0,125,0,756,0,216,996,410,947,878,509,207,577,85,801,291,686,925,0,729,0,304,0,539,0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code3 : code (3 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 3 j).val) := by
  unfold A
  rw [layout_eq]
  apply code_of_chunks (g := fun j => digits3[j.val]?.getD 0)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod3 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 3 := by
  unfold rowCheck V
  rw [PackedRowDigits1009.rowSum_eq,← dotList_eq,code_list]
  decide +kernel

private def digits4 : Array ℕ := #[545,986,849,808,848,216,362,89,524,400,633,688,895,999,413,790,737,578,950,752,24,958,391,1002,423,993,459,255,710,257,384,886,393,300,727,516,240,499,883,939,111,647,421,346,446,818,119,963,203,39,215,378,331,351,852,331,779,94,630,77,190,0,353,0,657,0,365,0,669,49,296,863,390,441,760,390,927,946,93,45,989,0,547,0,515,0,174,0,867,430,456,675,519,843,80,519,310,312,116,642,51,0,270,0,957,0,868,0,819,888,937,690,396,929,306,396,429,588,141,589,523,0,276,0,911,0,394,0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code4 : code (4 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 4 j).val) := by
  unfold A
  rw [layout_eq]
  apply code_of_chunks (g := fun j => digits4[j.val]?.getD 0)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod4 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 4 := by
  unfold rowCheck V
  rw [PackedRowDigits1009.rowSum_eq,← dotList_eq,code_list]
  decide +kernel

private def digits5 : Array ℕ := #[316,536,248,466,71,593,937,60,896,51,882,274,768,332,756,379,512,894,504,589,997,184,808,672,207,862,188,516,233,127,119,69,928,233,409,500,604,156,27,482,797,560,485,773,918,50,746,51,469,727,470,24,16,219,633,934,814,76,297,607,75,0,868,0,1004,0,845,0,912,409,1000,94,399,101,209,463,1002,634,911,948,546,0,709,0,569,0,703,0,949,305,837,339,226,697,743,328,651,569,33,628,681,0,657,0,560,0,206,0,964,481,880,2,674,775,305,246,236,679,277,471,763,0,745,0,420,0,659,0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code5 : code (5 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 5 j).val) := by
  unfold A
  rw [layout_eq]
  apply code_of_chunks (g := fun j => digits5[j.val]?.getD 0)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod5 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 5 := by
  unfold rowCheck V
  rw [PackedRowDigits1009.rowSum_eq,← dotList_eq,code_list]
  decide +kernel

private def digits6 : Array ℕ := #[363,798,506,593,543,635,390,812,648,624,995,183,525,954,1007,891,181,548,130,607,767,477,1008,950,373,845,948,437,865,534,900,632,494,102,444,971,669,420,107,259,800,733,45,637,395,343,306,901,670,404,32,318,453,511,902,680,345,305,815,522,565,0,133,0,757,0,267,0,957,815,624,147,257,379,436,143,169,398,253,89,423,0,71,0,131,0,666,0,118,285,602,559,387,343,951,180,121,882,8,613,476,0,421,0,52,0,41,0,366,46,653,246,636,243,812,507,324,769,897,499,399,0,160,0,281,0,435,0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code6 : code (6 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 6 j).val) := by
  unfold A
  rw [layout_eq]
  apply code_of_chunks (g := fun j => digits6[j.val]?.getD 0)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod6 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 6 := by
  unfold rowCheck V
  rw [PackedRowDigits1009.rowSum_eq,← dotList_eq,code_list]
  decide +kernel

private def digits7 : Array ℕ := #[201,152,412,543,549,626,794,444,266,919,234,568,984,714,767,68,116,158,800,976,647,168,774,16,106,40,905,196,569,862,584,995,225,637,160,397,500,855,804,658,172,617,212,299,794,490,744,383,986,111,958,485,696,617,769,949,845,876,258,119,911,0,458,0,20,0,428,0,463,968,237,239,861,872,225,813,406,440,641,456,218,0,958,0,738,0,860,0,974,476,54,80,94,237,907,479,233,675,261,883,816,0,346,0,513,0,81,0,301,346,141,321,806,787,70,522,216,249,177,680,449,0,455,0,835,0,716,0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code7 : code (7 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 7 j).val) := by
  unfold A
  rw [layout_eq]
  apply code_of_chunks (g := fun j => digits7[j.val]?.getD 0)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod7 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 7 := by
  unfold rowCheck V
  rw [PackedRowDigits1009.rowSum_eq,← dotList_eq,code_list]
  decide +kernel

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part0
