import SplitThirdSegments163

namespace RectangularH3.SmallWide.Split165
open RectangularH3.SmallWide.Split159.Pilot RectangularH3.SmallWide.Split163
noncomputable section

/-- A forward run is a consecutive segment of ordinary completion
marks. A constant run is a ticket evaluation reused for all of its
earlier/core/plain derivative rows. -/
structure ThirdRun where
  first : ℕ
  count : ℕ
  forward : Bool

def ThirdRun.raw (r : ThirdRun) (i : ℕ) : ℕ :=
  r.first+(if r.forward then i else 0)

def ThirdRun.expand (r : ThirdRun) : List ℕ :=
  (List.range r.count).map r.raw

def unitThirdRuns : Fin 30 → List ThirdRun
| 0 => [⟨39,12,true⟩,⟨513,15,false⟩]
| 1 => [⟨51,12,true⟩,⟨514,15,false⟩]
| 2 => [⟨63,12,true⟩,⟨515,15,false⟩]
| 3 => [⟨75,12,true⟩,⟨516,15,false⟩]
| 4 => [⟨87,12,true⟩,⟨517,15,false⟩]
| 5 => [⟨99,12,true⟩,⟨518,15,false⟩]
| 6 => [⟨111,12,true⟩,⟨519,15,false⟩]
| 7 => [⟨123,12,true⟩,⟨520,15,false⟩]
| 8 => [⟨207,16,true⟩,⟨526,10,false⟩,⟨493,1,false⟩]
| 9 => [⟨223,16,true⟩,⟨527,10,false⟩,⟨494,1,false⟩]
| 10 => [⟨239,17,true⟩,⟨521,9,false⟩,⟨488,1,false⟩]
| 11 => [⟨256,17,true⟩,⟨522,9,false⟩,⟨489,1,false⟩]
| 12 => [⟨273,17,true⟩,⟨523,9,false⟩,⟨490,1,false⟩]
| 13 => [⟨290,17,true⟩,⟨524,9,false⟩,⟨491,1,false⟩]
| 14 => [⟨307,17,true⟩,⟨525,9,false⟩,⟨492,1,false⟩]
| 15 => [⟨324,4,true⟩,⟨534,7,false⟩,⟨478,1,false⟩,⟨552,15,false⟩]
| 16 => [⟨328,19,true⟩,⟨535,7,false⟩,⟨479,1,false⟩]
| 17 => [⟨347,19,true⟩,⟨536,7,false⟩,⟨480,1,false⟩]
| 18 => [⟨366,19,true⟩,⟨537,7,false⟩,⟨481,1,false⟩]
| 19 => [⟨400,6,true⟩,⟨482,6,false⟩,⟨543,15,false⟩]
| 20 => [⟨406,6,true⟩,⟨483,6,false⟩,⟨544,15,false⟩]
| 21 => [⟨412,6,true⟩,⟨484,6,false⟩,⟨545,15,false⟩]
| 22 => [⟨418,6,true⟩,⟨485,6,false⟩,⟨546,15,false⟩]
| 23 => [⟨424,6,true⟩,⟨486,6,false⟩,⟨547,15,false⟩]
| 24 => [⟨430,6,true⟩,⟨487,6,false⟩,⟨548,15,false⟩]
| 25 => [⟨436,8,true⟩,⟨498,4,false⟩,⟨542,15,false⟩]
| 26 => [⟨444,11,true⟩,⟨474,1,false⟩,⟨538,15,false⟩]
| 27 => [⟨455,11,true⟩,⟨475,1,false⟩,⟨539,15,false⟩]
| 28 => [⟨466,8,true⟩,⟨499,3,true⟩,⟨476,1,false⟩,⟨540,15,false⟩]
| 29 => [⟨502,11,true⟩,⟨477,1,false⟩,⟨541,15,false⟩]
| _ => []

def unitThirdSlot : Fin 30 → Fin 39 := ![0,1,2,3,4,5,6,7,14,15,16,17,18,19,20,21,22,23,24,28,29,30,31,32,33,34,35,36,37,38]

def unitThirdLabels (s : Fin 30) : List ℕ :=
  (unitThirdRuns s).flatMap ThirdRun.expand

def unitThirdLookup (n : ℕ) : ℕ :=
  (thirdBlocks 0)[n / 16]! / 64 ^ (n % 16) % 64 % 39

def rawUnitOK (seat n : ℕ) : Bool :=
  decide (39 ≤ n) && decide (n < 553) && (unitThirdLookup n == seat)

def affineRunOK (seat : ℕ) (r : ThirdRun) : Bool :=
  if r.forward then (List.range r.count).all (fun i => rawUnitOK seat (r.raw i))
  else rawUnitOK seat r.first

def unitThirdCheck (s : Fin 30) : Bool :=
  (unitThirdLabels s).length == 27 &&
    (unitThirdRuns s).all (affineRunOK (unitThirdSlot s).val)

set_option maxHeartbeats 1000000 in
theorem unit_third_check (s : Fin 30) : unitThirdCheck s=true := by
  fin_cases s <;> decide +kernel

private theorem affineRunOK_sound {seat n : ℕ} {r : ThirdRun}
    (h : affineRunOK seat r=true) (hn : n∈r.expand) : rawUnitOK seat n=true := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hn
  unfold affineRunOK at h
  by_cases hf : r.forward
  · have h' : (List.range r.count).all (fun k => rawUnitOK seat (r.raw k))=true := by
      simpa only [if_pos hf] using h
    exact List.all_eq_true.mp h' i hi
  · simpa [ThirdRun.raw,hf] using h

theorem unit_third_labels_length (s : Fin 30) : (unitThirdLabels s).length=27 := by
  have h := (Bool.and_eq_true_iff.mp (unit_third_check s)).1
  simpa only [Nat.beq_eq_true_eq] using h

theorem unit_third_raw_ok (s : Fin 30) (n : ℕ) (hn : n∈unitThirdLabels s) :
    39≤n ∧ n<553 ∧ unitThirdLookup n=(unitThirdSlot s).val := by
  obtain ⟨r,hr,hmem⟩ := List.mem_flatMap.mp hn
  have h := affineRunOK_sound
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (unit_third_check s)).2 r hr) hmem
  simp only [rawUnitOK,Bool.and_eq_true,decide_eq_true_eq,Nat.beq_eq_true_eq] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

def unitThirdMark (s : Fin 30) (j : Fin 27) : Fin 593 :=
  let h : j.val<(unitThirdLabels s).length := (unit_third_labels_length s).symm ▸ j.isLt
  let n := (unitThirdLabels s)[j.val]'h
  ⟨n,lt_trans (unit_third_raw_ok s n (List.getElem_mem h)).2.1 (by decide)⟩

theorem unit_third_mark_facts (s : Fin 30) (j : Fin 27) :
    39≤(unitThirdMark s j).val ∧ (unitThirdMark s j).val<553 ∧
      thirdAssigned 0 (unitThirdMark s j)=unitThirdSlot s := by
  let h : j.val<(unitThirdLabels s).length := (unit_third_labels_length s).symm ▸ j.isLt
  let n := (unitThirdLabels s)[j.val]'h
  have hn := unit_third_raw_ok s n (List.getElem_mem h)
  exact ⟨hn.1,hn.2.1,Fin.ext hn.2.2⟩

#print axioms unit_third_check
#print axioms unit_third_mark_facts
end
end RectangularH3.SmallWide.Split165
