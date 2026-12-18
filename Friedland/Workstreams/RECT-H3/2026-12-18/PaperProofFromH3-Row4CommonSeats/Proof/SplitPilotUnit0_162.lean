import SplitUnitSeat162
import Mathlib.Tactic.FinCases

namespace RectangularH3.SmallWide.Split162.Pilot
open Matrix Submodule RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split159
noncomputable section
def unit0 : List ℕ := [39,40,41,42,43,44,45,46,47,48,49,50,513,514,515,516,517,518,519,520,521,522,523,524,525,526,527]
theorem good0 : unit0.Nodup ∧ unit0.length = 27 ∧ unit0.all (fun n => 39≤n && n<593) = true := by decide +kernel
def unit1 : List ℕ := [51,52,53,54,55,56,57,58,59,60,61,62,514,513,515,516,517,518,519,520,521,522,523,524,525,526,527]
theorem good1 : unit1.Nodup ∧ unit1.length = 27 ∧ unit1.all (fun n => 39≤n && n<593) = true := by decide +kernel
def unit2 : List ℕ := [63,64,65,66,67,68,69,70,71,72,73,74,515,513,514,516,517,518,519,520,521,522,523,524,525,526,527]
theorem good2 : unit2.Nodup ∧ unit2.length = 27 ∧ unit2.all (fun n => 39≤n && n<593) = true := by decide +kernel
def unit3 : List ℕ := [75,76,77,78,79,80,81,82,83,84,85,86,516,513,514,515,517,518,519,520,521,522,523,524,525,526,527]
theorem good3 : unit3.Nodup ∧ unit3.length = 27 ∧ unit3.all (fun n => 39≤n && n<593) = true := by decide +kernel
def unit4 : List ℕ := [87,88,89,90,91,92,93,94,95,96,97,98,517,513,514,515,516,518,519,520,521,522,523,524,525,526,527]
theorem good4 : unit4.Nodup ∧ unit4.length = 27 ∧ unit4.all (fun n => 39≤n && n<593) = true := by decide +kernel
def unit5 : List ℕ := [99,100,101,102,103,104,105,106,107,108,109,110,518,513,514,515,516,517,519,520,521,522,523,524,525,526,527]
theorem good5 : unit5.Nodup ∧ unit5.length = 27 ∧ unit5.all (fun n => 39≤n && n<593) = true := by decide +kernel
def unit6 : List ℕ := [111,112,113,114,115,116,117,118,119,120,121,122,519,513,514,515,516,517,518,520,521,522,523,524,525,526,527]
theorem good6 : unit6.Nodup ∧ unit6.length = 27 ∧ unit6.all (fun n => 39≤n && n<593) = true := by decide +kernel
def unit7 : List ℕ := [123,124,125,126,127,128,129,130,131,132,133,134,520,513,514,515,516,517,518,519,521,522,523,524,525,526,527]
theorem good7 : unit7.Nodup ∧ unit7.length = 27 ∧ unit7.all (fun n => 39≤n && n<593) = true := by decide +kernel
def unit14 : List ℕ := [207,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,526,513,514,515,516,517,518,519,520,527,493]
theorem good14 : unit14.Nodup ∧ unit14.length = 27 ∧ unit14.all (fun n => 39≤n && n<593) = true := by decide +kernel
def unit15 : List ℕ := [223,224,225,226,227,228,229,230,231,232,233,234,235,236,237,238,527,513,514,515,516,517,518,519,520,526,494]
theorem good15 : unit15.Nodup ∧ unit15.length = 27 ∧ unit15.all (fun n => 39≤n && n<593) = true := by decide +kernel
def unit16 : List ℕ := [239,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255,521,513,514,515,516,517,518,519,520,488]
theorem good16 : unit16.Nodup ∧ unit16.length = 27 ∧ unit16.all (fun n => 39≤n && n<593) = true := by decide +kernel
def unit17 : List ℕ := [256,257,258,259,260,261,262,263,264,265,266,267,268,269,270,271,272,522,513,514,515,516,517,518,519,520,489]
theorem good17 : unit17.Nodup ∧ unit17.length = 27 ∧ unit17.all (fun n => 39≤n && n<593) = true := by decide +kernel
def unit18 : List ℕ := [273,274,275,276,277,278,279,280,281,282,283,284,285,286,287,288,289,523,513,514,515,516,517,518,519,520,490]
theorem good18 : unit18.Nodup ∧ unit18.length = 27 ∧ unit18.all (fun n => 39≤n && n<593) = true := by decide +kernel
def unit19 : List ℕ := [290,291,292,293,294,295,296,297,298,299,300,301,302,303,304,305,306,524,513,514,515,516,517,518,519,520,491]
theorem good19 : unit19.Nodup ∧ unit19.length = 27 ∧ unit19.all (fun n => 39≤n && n<593) = true := by decide +kernel
def unit20 : List ℕ := [307,308,309,310,311,312,313,314,315,316,317,318,319,320,321,322,323,525,513,514,515,516,517,518,519,520,492]
theorem good20 : unit20.Nodup ∧ unit20.length = 27 ∧ unit20.all (fun n => 39≤n && n<593) = true := by decide +kernel
def unit21 : List ℕ := [324,325,326,327,534,528,529,530,531,532,533,478,552,538,539,540,541,542,543,544,545,546,547,548,549,550,551]
theorem good21 : unit21.Nodup ∧ unit21.length = 27 ∧ unit21.all (fun n => 39≤n && n<593) = true := by decide +kernel
def unit22 : List ℕ := [328,329,330,331,332,333,334,335,336,337,338,339,340,341,342,343,344,345,346,535,528,529,530,531,532,533,479]
theorem good22 : unit22.Nodup ∧ unit22.length = 27 ∧ unit22.all (fun n => 39≤n && n<593) = true := by decide +kernel
def unit23 : List ℕ := [347,348,349,350,351,352,353,354,355,356,357,358,359,360,361,362,363,364,365,536,528,529,530,531,532,533,480]
theorem good23 : unit23.Nodup ∧ unit23.length = 27 ∧ unit23.all (fun n => 39≤n && n<593) = true := by decide +kernel
def unit24 : List ℕ := [366,367,368,369,370,371,372,373,374,375,376,377,378,379,380,381,382,383,384,537,528,529,530,531,532,533,481]
theorem good24 : unit24.Nodup ∧ unit24.length = 27 ∧ unit24.all (fun n => 39≤n && n<593) = true := by decide +kernel
def unit28 : List ℕ := [400,401,402,403,404,405,482,483,484,485,486,487,543,538,539,540,541,542,544,545,546,547,548,549,550,551,552]
theorem good28 : unit28.Nodup ∧ unit28.length = 27 ∧ unit28.all (fun n => 39≤n && n<593) = true := by decide +kernel
def unit29 : List ℕ := [406,407,408,409,410,411,483,482,484,485,486,487,544,538,539,540,541,542,543,545,546,547,548,549,550,551,552]
theorem good29 : unit29.Nodup ∧ unit29.length = 27 ∧ unit29.all (fun n => 39≤n && n<593) = true := by decide +kernel
def unit30 : List ℕ := [412,413,414,415,416,417,484,482,483,485,486,487,545,538,539,540,541,542,543,544,546,547,548,549,550,551,552]
theorem good30 : unit30.Nodup ∧ unit30.length = 27 ∧ unit30.all (fun n => 39≤n && n<593) = true := by decide +kernel
def unit31 : List ℕ := [418,419,420,421,422,423,485,482,483,484,486,487,546,538,539,540,541,542,543,544,545,547,548,549,550,551,552]
theorem good31 : unit31.Nodup ∧ unit31.length = 27 ∧ unit31.all (fun n => 39≤n && n<593) = true := by decide +kernel
def unit32 : List ℕ := [424,425,426,427,428,429,486,482,483,484,485,487,547,538,539,540,541,542,543,544,545,546,548,549,550,551,552]
theorem good32 : unit32.Nodup ∧ unit32.length = 27 ∧ unit32.all (fun n => 39≤n && n<593) = true := by decide +kernel
def unit33 : List ℕ := [430,431,432,433,434,435,487,482,483,484,485,486,548,538,539,540,541,542,543,544,545,546,547,549,550,551,552]
theorem good33 : unit33.Nodup ∧ unit33.length = 27 ∧ unit33.all (fun n => 39≤n && n<593) = true := by decide +kernel
def unit34 : List ℕ := [436,437,438,439,440,441,442,443,498,495,496,497,542,538,539,540,541,543,544,545,546,547,548,549,550,551,552]
theorem good34 : unit34.Nodup ∧ unit34.length = 27 ∧ unit34.all (fun n => 39≤n && n<593) = true := by decide +kernel
def unit35 : List ℕ := [444,445,446,447,448,449,450,451,452,453,454,474,538,539,540,541,542,543,544,545,546,547,548,549,550,551,552]
theorem good35 : unit35.Nodup ∧ unit35.length = 27 ∧ unit35.all (fun n => 39≤n && n<593) = true := by decide +kernel
def unit36 : List ℕ := [455,456,457,458,459,460,461,462,463,464,465,475,539,538,540,541,542,543,544,545,546,547,548,549,550,551,552]
theorem good36 : unit36.Nodup ∧ unit36.length = 27 ∧ unit36.all (fun n => 39≤n && n<593) = true := by decide +kernel
def unit37 : List ℕ := [466,467,468,469,470,471,472,473,499,500,501,476,540,538,539,541,542,543,544,545,546,547,548,549,550,551,552]
theorem good37 : unit37.Nodup ∧ unit37.length = 27 ∧ unit37.all (fun n => 39≤n && n<593) = true := by decide +kernel
def unit38 : List ℕ := [502,503,504,505,506,507,508,509,510,511,512,477,541,538,539,540,542,543,544,545,546,547,548,549,550,551,552]
theorem good38 : unit38.Nodup ∧ unit38.length = 27 ∧ unit38.all (fun n => 39≤n && n<593) = true := by decide +kernel
def slots : Fin 30 → Fin 39 := ![0,1,2,3,4,5,6,7,14,15,16,17,18,19,20,21,22,23,24,28,29,30,31,32,33,34,35,36,37,38]
def unitLabels : Fin 30 → List ℕ
  | 0 => unit0
  | 1 => unit1
  | 2 => unit2
  | 3 => unit3
  | 4 => unit4
  | 5 => unit5
  | 6 => unit6
  | 7 => unit7
  | 8 => unit14
  | 9 => unit15
  | 10 => unit16
  | 11 => unit17
  | 12 => unit18
  | 13 => unit19
  | 14 => unit20
  | 15 => unit21
  | 16 => unit22
  | 17 => unit23
  | 18 => unit24
  | 19 => unit28
  | 20 => unit29
  | 21 => unit30
  | 22 => unit31
  | 23 => unit32
  | 24 => unit33
  | 25 => unit34
  | 26 => unit35
  | 27 => unit36
  | 28 => unit37
  | 29 => unit38
  | _ => []
theorem unitLabels_good (s : Fin 30) :
  (unitLabels s).Nodup ∧ (unitLabels s).length=27 ∧
    (unitLabels s).all (fun n => 39≤n && n<593)=true := by
  fin_cases s
  · exact good0
  · exact good1
  · exact good2
  · exact good3
  · exact good4
  · exact good5
  · exact good6
  · exact good7
  · exact good14
  · exact good15
  · exact good16
  · exact good17
  · exact good18
  · exact good19
  · exact good20
  · exact good21
  · exact good22
  · exact good23
  · exact good24
  · exact good28
  · exact good29
  · exact good30
  · exact good31
  · exact good32
  · exact good33
  · exact good34
  · exact good35
  · exact good36
  · exact good37
  · exact good38

theorem unit_bound (s : Fin 30) (n : ℕ) (hn : n ∈ unitLabels s) : 39≤n ∧ n<593 := by
  have hh := List.all_eq_true.mp (unitLabels_good s).2.2 n hn
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using hh

def unitMarks (s : Fin 30) : Fin 27 ↪ Fin 593 where
  toFun j := ⟨(unitLabels s)[j.val]'(by rw [(unitLabels_good s).2.1]; exact j.isLt),
    (unit_bound s _ (List.getElem_mem _)).2⟩
  inj' := by
    intro i j h
    apply Fin.ext
    exact (List.getElem_inj (unitLabels_good s).1).mp (congrArg Fin.val h)

theorem unit30_local (s : Fin 30) (E : Fin 39 ⊕ Fin 27 ≃ Fin 66) :
    ∃ p : RawVar 593 66 → ℂ,
      span ℂ (Set.range (fun j : Fin 27 => vecMul (fun i => p (unitMarks s j,i))
        ((polyHead E (markRows (Fin.castLEEmb (by decide) : Fin 39 ↪ Fin 593))).map (MvPolynomial.eval p))))=⊤ := by
  apply unit_seat_local (b:=66) (s:=39)
  intro i j e
  have h := (unit_bound s _ (List.getElem_mem (l:=unitLabels s)
    (n:=j.val) (by rw [(unitLabels_good s).2.1]; exact j.isLt))).1
  have he := congrArg Fin.val e
  change i.val=(unitLabels s)[j.val]'(by rw [(unitLabels_good s).2.1]; exact j.isLt) at he
  omega

#print axioms unit30_local
end
end RectangularH3.SmallWide.Split162.Pilot
