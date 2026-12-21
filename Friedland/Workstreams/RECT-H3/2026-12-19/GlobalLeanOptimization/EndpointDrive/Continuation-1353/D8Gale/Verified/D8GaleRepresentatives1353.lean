import D8GaleRawData1353
import D8GaleTwoSize1353
import D8GaleFiniteInjective1353

namespace RectangularH3.Case3aD8Gale
open Gale
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩

private def slots8 : Array Nat := #[375,376,377,378,379,380,381,382,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48]
private def slots2 : Array Nat := #[375,376,377,378,379,380,381,382,0,1,2,3,4,5]
private def s8 (j : I8) : Fin 437 := ⟨slots8[(finSumFinEquiv j).val]! % 437,Nat.mod_lt _ (by decide)⟩
private def s2 (j : I2) : Fin 437 := ⟨slots2[(finSumFinEquiv j).val]! % 437,Nat.mod_lt _ (by decide)⟩
def e8 : I8 ↪ Fin 437 := ⟨s8,by unfold Function.Injective; decide +kernel⟩
def e2 : I2 ↪ Fin 437 := ⟨s2,by unfold Function.Injective; decide +kernel⟩

private def R8 : Array (Array Nat) := #[#[477,516,761,959,35,145,830,957,251,314,876,427,275,835,259,412,649,554,86,27,873,760,845,542,824,332,456,795,125,305,125,457,985,135,386,406,912,205,506,264,20,757,62,282,502,489,117,989,755],#[970,92,731,295,546,933,279,732,162,325,978,424,520,295,116,428,629,459,783,366,618,779,925,431,39,724,533,879,463,371,62,461,647,777,860,216,598,811,262,347,847,586,514,679,515,989,759,54,149],#[549,827,69,689,766,794,881,193,560,809,361,193,483,82,221,862,673,869,847,884,313,476,622,276,927,7,845,651,255,726,416,843,1007,284,474,217,698,645,852,812,985,972,902,151,42,486,348,902,804],#[426,580,594,898,24,494,679,457,927,959,834,468,893,73,666,270,247,685,775,896,213,879,838,317,63,778,832,464,165,147,378,763,319,31,697,750,180,565,399,505,5,640,264,559,424,615,106,367,638],#[774,383,24,731,509,659,160,435,891,875,319,637,84,817,270,344,974,548,882,198,764,1005,77,245,148,259,313,73,905,260,929,769,174,704,780,129,130,379,69,424,484,670,577,460,222,591,459,847,704],#[733,576,368,284,452,576,371,147,110,44,205,411,286,178,316,720,315,927,581,139,980,889,781,158,798,706,766,719,602,344,925,989,695,361,504,565,77,89,492,566,214,266,133,924,510,277,792,967,297],#[906,775,801,530,918,150,88,973,494,405,736,297,642,854,810,125,977,740,704,189,931,396,949,233,94,848,588,393,984,983,11,630,815,699,606,526,538,311,144,399,702,949,971,203,30,997,677,765,821],#[363,873,647,649,384,346,384,720,508,20,16,194,498,605,980,786,288,518,754,892,446,722,211,463,913,385,16,796,306,442,1008,390,264,235,856,216,611,239,813,724,635,429,365,958,767,395,26,129,450]]
private def R2 : Array (Array Nat) := #[#[464,375,992,481,800,128,378,224,144,567,142,391],#[692,798,564,610,297,869,186,738,89,607,253,290]]
def L8 (i : Fin 8) : I8 → ℤ :=
  Sum.elim (fun j => if j=i then 1 else 0) (fun j => ((R8[i.val]!)[j.val]! : Nat))
def L2 (i : Fin 2) : I2 → ℤ :=
  Sum.elim (fun j => if j=i then 1 else 0) (fun j => ((R2[i.val]!)[j.val]! : Nat))

private theorem L8_read (i : Fin 8) (j : I8) : (L8 i j : ℂ) = coeff8 i j := by
  cases j with
  | inl j => by_cases h : j=i <;> simp [L8,coeff8,h]
  | inr j => rfl
private theorem L2_read (i : Fin 2) (j : I2) : (L2 i j : ℂ) = coeff2 i j := by
  cases j with
  | inl j => by_cases h : j=i <;> simp [L2,coeff2,h]
  | inr j => rfl

/-- Exact target for the two representative finite certificates.  Each
injectivity statement concerns the complete actual integral Gale test,
not the numerical reduced matrix in isolation. -/
theorem grid_13_38_375_of_two_mod_tests1353
    (h8 : Function.Injective ((integralGaleTest e8 L8 x y).map
      (Int.castRingHom (ZMod 1009))).mulVec)
    (h2 : Function.Injective ((integralGaleTest e2 L2 x y).map
      (Int.castRingHom (ZMod 1009))).mulVec) : GridSpan 13 38 375 437 := by
  apply grid_13_38_375_of_two_gale_witnesses1353
  · exact ⟨e8,_,_,by simpa only [L8_read] using actual_gale_of_mod_injective1353 e8 L8 x y h8⟩
  · exact ⟨e2,_,_,by simpa only [L2_read] using actual_gale_of_mod_injective1353 e2 L2 x y h2⟩

#print axioms grid_13_38_375_of_two_mod_tests1353
end RectangularH3.Case3aD8Gale
