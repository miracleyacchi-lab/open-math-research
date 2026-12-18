import Mathlib.Tactic.FinCases
import Mathlib.Logic.Equiv.Fin.Basic
import SplitFrozenNestedVandermonde172
import SplitFullChart165


namespace RectangularH3.SmallWide.Split169

def r8NestedSlots (s : Fin 13) : Fin 39 := (#[4,26,27,28,29,30,31,32,33,34,35,36,37] : Array (Fin 39))[s.val]!

def r8ReceiptMiddleLiteral (s : Fin 13) : Fin 27 → Option ℕ :=
  fun j => ((#[#[some 28,some 29,some 30,some 31,some 32,some 33,some 34,some 241,some 237,some 238,some 239,some 240,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 250,some 222,some 218,some 219,some 220,none,none],#[some 433,some 434,some 435,some 436,some 437,some 438,some 439,some 440,some 441,some 442,some 443,some 444,some 445,some 263,none,none,none,none,none,none,none,none,none,none,none,none,none],#[some 446,some 447,some 448,some 449,some 450,some 451,some 452,some 453,some 454,some 455,some 456,some 457,some 458,some 264,some 263,none,none,none,none,none,none,none,none,none,none,none,none],#[some 459,some 460,some 461,some 462,some 463,some 464,some 465,some 466,some 467,some 468,some 469,some 470,some 471,some 265,some 263,some 264,none,none,none,none,none,none,none,none,none,none,none],#[some 472,some 473,some 474,some 475,some 476,some 477,some 478,some 479,some 480,some 481,some 482,some 483,some 484,some 266,some 263,some 264,some 265,none,none,none,none,none,none,none,none,none,none],#[some 485,some 486,some 487,some 488,some 489,some 490,some 491,some 492,some 493,some 494,some 495,some 496,some 497,some 267,some 263,some 264,some 265,some 266,none,none,none,none,none,none,none,none,none],#[some 498,some 499,some 500,some 501,some 502,some 503,some 504,some 505,some 506,some 507,some 508,some 509,some 510,some 268,some 263,some 264,some 265,some 266,some 267,none,none,none,none,none,none,none,none],#[some 511,some 512,some 513,some 514,some 515,some 516,some 517,some 518,some 519,some 520,some 521,some 522,some 523,some 269,some 263,some 264,some 265,some 266,some 267,some 268,none,none,none,none,none,none,none],#[some 524,some 525,some 526,some 527,some 528,some 529,some 530,some 531,some 532,some 533,some 534,some 535,some 536,some 270,some 263,some 264,some 265,some 266,some 267,some 268,some 269,none,none,none,none,none,none],#[some 537,some 538,some 539,some 540,some 541,some 542,some 543,some 544,some 545,some 546,some 547,some 275,some 263,some 264,some 265,some 266,some 267,some 268,some 269,some 270,none,some 206,some 205,some 207,some 208,some 209,some 210],#[some 548,some 549,some 550,some 551,some 552,some 553,some 554,some 555,some 556,some 557,some 558,some 271,some 263,some 264,some 265,some 266,some 267,some 268,some 269,some 270,some 218,none,none,none,none,none,none],#[some 559,some 560,some 561,some 562,some 563,some 564,some 565,some 566,some 567,some 568,some 569,some 272,some 263,some 264,some 265,some 266,some 267,some 268,some 269,some 270,some 219,some 218,none,none,none,none,none],#[some 570,some 571,some 572,some 573,some 574,some 575,some 576,some 577,some 578,some 579,some 580,some 273,some 263,some 264,some 265,some 266,some 267,some 268,some 269,some 270,some 220,some 218,some 219,none,none,none,none]] : Array (Array (Option ℕ)))[s.val]!)[j.val]!

def r8NestedThird (s : Fin 13) : Fin 27 → Fin 593 :=
  fun j => ((#[#[28,29,30,31,32,33,34,241,241,241,241,241,241,241,241,241,241,241,241,241,241,222,222,222,222,222,222],#[433,434,435,436,437,438,439,440,441,442,443,444,445,263,263,263,263,263,263,263,263,263,263,263,263,263,263],#[446,447,448,449,450,451,452,453,454,455,456,457,458,264,264,264,264,264,264,264,264,264,264,264,264,264,264],#[459,460,461,462,463,464,465,466,467,468,469,470,471,265,265,265,265,265,265,265,265,265,265,265,265,265,265],#[472,473,474,475,476,477,478,479,480,481,482,483,484,266,266,266,266,266,266,266,266,266,266,266,266,266,266],#[485,486,487,488,489,490,491,492,493,494,495,496,497,267,267,267,267,267,267,267,267,267,267,267,267,267,267],#[498,499,500,501,502,503,504,505,506,507,508,509,510,268,268,268,268,268,268,268,268,268,268,268,268,268,268],#[511,512,513,514,515,516,517,518,519,520,521,522,523,269,269,269,269,269,269,269,269,269,269,269,269,269,269],#[524,525,526,527,528,529,530,531,532,533,534,535,536,270,270,270,270,270,270,270,270,270,270,270,270,270,270],#[537,538,539,540,541,542,543,544,545,546,547,275,275,275,275,275,275,275,275,275,275,206,206,206,206,206,206],#[548,549,550,551,552,553,554,555,556,557,558,271,271,271,271,271,271,271,271,271,218,218,218,218,218,218,218],#[559,560,561,562,563,564,565,566,567,568,569,272,272,272,272,272,272,272,272,272,219,219,219,219,219,219,219],#[570,571,572,573,574,575,576,577,578,579,580,273,273,273,273,273,273,273,273,273,220,220,220,220,220,220,220]] : Array (Array (Fin 593)))[s.val]!)[j.val]!

end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169

structure R8EmbeddingData where
  m : ℕ
  s : ℕ
  base : ℕ
  succBase : ℕ
  cutoff : ℕ
  units : List ℕ
  survivors : List ℕ
  outside : List ℕ
  reserved : List ℕ
  deriving Inhabited

def r8EmbeddingData : Fin 13 → R8EmbeddingData
  | 0 => ⟨40,39,197,237,14,[21,22,23,25],[11,12],[28,29,30,31,32,33,34],[4,0,1,2,3,5,6,7,8,9,10,11,12,13]⟩
  | 1 => ⟨39,40,237,276,26,[26],[0,1,2,3,4,5,6,7,8,9,10,11,12],[433,434,435,436,437,438,439,440,441,442,443,444,445],[]⟩
  | 2 => ⟨39,40,237,276,26,[26,27],[1,2,3,4,5,6,7,8,9,10,11,12],[446,447,448,449,450,451,452,453,454,455,456,457,458],[]⟩
  | 3 => ⟨39,40,237,276,26,[26,27,28],[2,3,4,5,6,7,8,9,10,11,12],[459,460,461,462,463,464,465,466,467,468,469,470,471],[]⟩
  | 4 => ⟨39,40,237,276,26,[26,27,28,29],[3,4,5,6,7,8,9,10,11,12],[472,473,474,475,476,477,478,479,480,481,482,483,484],[]⟩
  | 5 => ⟨39,40,237,276,26,[26,27,28,29,30],[4,5,6,7,8,9,10,11,12],[485,486,487,488,489,490,491,492,493,494,495,496,497],[]⟩
  | 6 => ⟨39,40,237,276,26,[26,27,28,29,30,31],[5,6,7,8,9,10,11,12],[498,499,500,501,502,503,504,505,506,507,508,509,510],[]⟩
  | 7 => ⟨39,40,237,276,26,[26,27,28,29,30,31,32],[6,7,8,9,10,11,12],[511,512,513,514,515,516,517,518,519,520,521,522,523],[]⟩
  | 8 => ⟨39,40,237,276,26,[26,27,28,29,30,31,32,33],[7,8,9,10,11,12],[524,525,526,527,528,529,530,531,532,533,534,535,536],[]⟩
  | 9 => ⟨39,40,237,276,26,[26,27,28,29,30,31,32,33,38],[12],[537,538,539,540,541,542,543,544,545,546,547,206,205,207,208,209,210],[]⟩
  | 10 => ⟨40,39,197,237,14,[21],[7,8,9,10,11,12],[548,549,550,551,552,553,554,555,556,557,558],[34,26,27,28,29,30,31,32,33]⟩
  | 11 => ⟨40,39,197,237,14,[21,22],[8,9,10,11,12],[559,560,561,562,563,564,565,566,567,568,569],[35,26,27,28,29,30,31,32,33]⟩
  | 12 => ⟨40,39,197,237,14,[21,22,23],[9,10,11,12],[570,571,572,573,574,575,576,577,578,579,580],[36,26,27,28,29,30,31,32,33]⟩
  | _ => default


/-- Ledger constraints checked once per actual seat, not pairwise across the large label set. -/
structure R8EmbeddingOK (X : R8EmbeddingData) : Prop where
  m_eq : (66-X.s)+13=X.m
  width : 66-X.s ≤ 39
  cutoff_lo : 13 ≤ X.cutoff
  cutoff_hi : X.cutoff ≤ X.m
  bank_sum : (X.units.length+X.survivors.length)+(X.outside.length+X.reserved.length)=27
  phys_bounds : X.base+X.m ≤ 593 ∧ X.succBase+X.s ≤ 593
  intervals :
    (X.base+X.m ≤ X.succBase ∨ X.succBase+X.s ≤ X.base) ∧
    (X.base+X.m ≤ 316 ∨ 355 ≤ X.base) ∧
    (X.succBase+X.s ≤ 316 ∨ 355 ≤ X.succBase)
  units_nd : X.units.Nodup
  survives_nd : X.survivors.Nodup
  outside_nd : X.outside.Nodup
  reserved_nd : X.reserved.Nodup
  units_ok : X.units.all (fun j => (X.cutoff≤j) && (j<X.m))=true
  survives_ok : X.survivors.all (fun j => j<13)=true
  outside_ok : X.outside.all (fun j => (j<593) &&
    ((j<X.base)||(X.base+X.m≤j)) &&
    ((j<X.succBase)||(X.succBase+X.s≤j)) &&
    ((j<316)||(355≤j)))=true
  reserved_ok : X.reserved.all (fun j => j<X.s)=true

set_option maxHeartbeats 3000000 in
theorem r8_embedding_ok (j : Fin 13) : R8EmbeddingOK (r8EmbeddingData j) := by
  fin_cases j <;> constructor <;> decide +kernel

private theorem get_mem_exact8 (L : List ℕ) (j : Fin L.length) : L[j.val] ∈ L :=
  List.getElem_mem j.isLt

def embedList8 (L : List ℕ) (n : ℕ) (hnd : L.Nodup)
    (h : ∀ j ∈ L, j<n) : Fin L.length ↪ Fin n where
  toFun j := ⟨L[j.val],h _ (get_mem_exact8 L j)⟩
  inj' := fun i j he => Fin.ext ((List.getElem_inj hnd).mp (congrArg Fin.val he))

theorem get_units_bounds8 (X : R8EmbeddingData) (h : R8EmbeddingOK X)
    (j : ℕ) (hj : j∈X.units) : X.cutoff≤j ∧ j<X.m := by
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using List.all_eq_true.mp h.units_ok j hj

theorem get_outside_bounds8 (X : R8EmbeddingData) (h : R8EmbeddingOK X)
    (j : ℕ) (hj : j∈X.outside) :
    ((j<593 ∧ (j<X.base ∨ X.base+X.m≤j)) ∧
      (j<X.succBase ∨ X.succBase+X.s≤j)) ∧
      (j<316 ∨ 355≤j) := by
  simpa only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] using List.all_eq_true.mp h.outside_ok j hj

def r8UnitsEmb (X : R8EmbeddingData) (h : R8EmbeddingOK X) : Fin X.units.length ↪ Fin X.m :=
  embedList8 X.units X.m h.units_nd fun j hj => (get_units_bounds8 X h j hj).2

theorem r8_units_cutoff (X : R8EmbeddingData) (h : R8EmbeddingOK X) (j : Fin X.units.length) :
    X.cutoff≤(r8UnitsEmb X h j).val :=
  (get_units_bounds8 X h _ (get_mem_exact8 X.units j)).1

def r8SurvivesEmb (X : R8EmbeddingData) (h : R8EmbeddingOK X) :
    Fin X.survivors.length ↪ Fin 13 :=
  embedList8 X.survivors 13 h.survives_nd fun j hj => by
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp h.survives_ok j hj

def r8ReservedEmb (X : R8EmbeddingData) (h : R8EmbeddingOK X) :
    Fin X.reserved.length ↪ Fin X.s :=
  embedList8 X.reserved X.s h.reserved_nd fun j hj => by
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp h.reserved_ok j hj

def r8OutsideEmb (X : R8EmbeddingData) (h : R8EmbeddingOK X) :
    Fin X.outside.length ↪ Fin 593 :=
  embedList8 X.outside 593 h.outside_nd fun j hj => (get_outside_bounds8 X h j hj).1.1.1

#print axioms r8_embedding_ok
#print axioms r8UnitsEmb
end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169

private def offset593 {n : ℕ} (a : ℕ) (h : a+n≤593) : Fin n ↪ Fin 593 where
  toFun j := ⟨a+j.val, by have := j.isLt; omega⟩
  inj' := by
    intro i j e
    exact Fin.ext (by have e' := congrArg Fin.val e; change a+i.val=a+j.val at e'; omega)

private theorem offset593_val {n : ℕ} (a : ℕ) (h : a+n≤593) (j : Fin n) :
    (offset593 a h j).val=a+j.val := rfl

theorem r8OutsideMembership (X : R8EmbeddingData) (h : R8EmbeddingOK X) (j : Fin X.outside.length) :
    (r8OutsideEmb X h j).val∈X.outside := List.getElem_mem j.isLt

def r8FrozenLabels (X : R8EmbeddingData) (h : R8EmbeddingOK X) :
    RectangularH3.SmallWide.Split172.Labels 593 X.m X.s 39 X.outside.length X.reserved.length where
  donor := offset593 X.base h.phys_bounds.1
  successor := offset593 X.succBase h.phys_bounds.2
  receiver := offset593 316 (by decide)
  ordinary := r8OutsideEmb X h
  reserved := r8ReservedEmb X h
  distinct := by
    rintro (i|(i|(i|i))) (j|(j|(j|j))) e
    all_goals simp only [Sum.elim_inl,Sum.elim_inr] at e
    all_goals have z := congrArg Fin.val e
    all_goals try simp only [offset593_val] at z
    all_goals have hi := i.isLt; have hj := j.isLt
    all_goals obtain ⟨a,b,c⟩ := h.intervals
    all_goals try have oi := get_outside_bounds8 X h _ (r8OutsideMembership X h i)
    all_goals try have oj := get_outside_bounds8 X h _ (r8OutsideMembership X h j)
    all_goals try simp only [Sum.inl.injEq,Sum.inr.injEq]
    all_goals
      first
      | exact Fin.ext (by omega)
      | exact (r8OutsideEmb X h).injective e
      | exfalso; omega

#print axioms r8FrozenLabels
end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169

def r8DonorUnitBank (s : Fin 13) : Array (Fin 27) :=
  (#[#[22,23,24,21],#[13],#[14,13],#[14,15,13],#[14,15,16,13],#[14,15,16,17,13],#[14,15,16,17,18,13],#[14,15,16,17,18,19,13],#[14,15,16,17,18,19,20,13],#[12,13,14,15,16,17,18,19,11],#[20],#[21,20],#[21,22,20]] : Array (Array (Fin 27)))[s.val]!

def r8DonorSurvivorBank (s : Fin 13) : Array (Fin 27) :=
  (#[#[25,26],#[14,15,16,17,18,19,20,21,22,23,24,25,26],#[15,16,17,18,19,20,21,22,23,24,25,26],#[16,17,18,19,20,21,22,23,24,25,26],#[17,18,19,20,21,22,23,24,25,26],#[18,19,20,21,22,23,24,25,26],#[19,20,21,22,23,24,25,26],#[20,21,22,23,24,25,26],#[21,22,23,24,25,26],#[20],#[21,22,23,24,25,26],#[22,23,24,25,26],#[23,24,25,26]] : Array (Array (Fin 27)))[s.val]!

def r8ExternalBank (s : Fin 13) : Array (Fin 27) :=
  (#[#[0,1,2,3,4,5,6],#[0,1,2,3,4,5,6,7,8,9,10,11,12],#[0,1,2,3,4,5,6,7,8,9,10,11,12],#[0,1,2,3,4,5,6,7,8,9,10,11,12],#[0,1,2,3,4,5,6,7,8,9,10,11,12],#[0,1,2,3,4,5,6,7,8,9,10,11,12],#[0,1,2,3,4,5,6,7,8,9,10,11,12],#[0,1,2,3,4,5,6,7,8,9,10,11,12],#[0,1,2,3,4,5,6,7,8,9,10,11,12],#[0,1,2,3,4,5,6,7,8,9,10,21,22,23,24,25,26],#[0,1,2,3,4,5,6,7,8,9,10],#[0,1,2,3,4,5,6,7,8,9,10],#[0,1,2,3,4,5,6,7,8,9,10]] : Array (Array (Fin 27)))[s.val]!

def r8ReservedBank (s : Fin 13) : Array (Fin 27) :=
  (#[#[7,8,9,10,11,12,13,14,15,16,17,18,19,20],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[11,12,13,14,15,16,17,18,19],#[11,12,13,14,15,16,17,18,19],#[11,12,13,14,15,16,17,18,19]] : Array (Array (Fin 27)))[s.val]!


abbrev R8NestedBank (s : Fin 13) :=
  (Fin (r8DonorUnitBank s).size ⊕ Fin (r8DonorSurvivorBank s).size) ⊕
    (Fin (r8ExternalBank s).size ⊕ Fin (r8ReservedBank s).size)

def r8BankToReceipt (s : Fin 13) : R8NestedBank s → Fin 27 :=
  Sum.elim (Sum.elim (fun i => (r8DonorUnitBank s)[i.val])
                    (fun i => (r8DonorSurvivorBank s)[i.val]))
           (Sum.elim (fun i => (r8ExternalBank s)[i.val])
                    (fun i => (r8ReservedBank s)[i.val]))

set_option maxHeartbeats 3000000 in
theorem r8BankBijective (s : Fin 13) : Function.Bijective (r8BankToReceipt s) := by
  unfold Function.Bijective Function.Injective Function.Surjective
  fin_cases s <;> decide +kernel

noncomputable def r8NestedBankEquiv (s : Fin 13) : R8NestedBank s ≃ Fin 27 :=
  Equiv.ofBijective (r8BankToReceipt s) (r8BankBijective s)

/-- A banked rank chart may use this exact order (rather than a new chart).
The direction of the equivalence is bank to physical receipt. -/
def r8BankThird (s : Fin 13) (j : R8NestedBank s) : Fin 593 :=
  r8NestedThird s (r8BankToReceipt s j)

def r8BankMiddle (s : Fin 13) (j : R8NestedBank s) : Option ℕ :=
  r8ReceiptMiddleLiteral s (r8BankToReceipt s j)

#print axioms r8BankBijective
#print axioms r8NestedBankEquiv
end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169

theorem r8_bank_sizes (j : Fin 13) :
    let X := r8EmbeddingData j
    X.units.length = (r8DonorUnitBank j).size ∧
    X.survivors.length = (r8DonorSurvivorBank j).size ∧
    X.outside.length = (r8ExternalBank j).size ∧
    X.reserved.length = (r8ReservedBank j).size := by
  fin_cases j <;> decide +kernel

abbrev R8ActualBank (j : Fin 13) :=
  let X := r8EmbeddingData j
  (Fin X.units.length ⊕ Fin X.survivors.length) ⊕
    (Fin X.outside.length ⊕ Fin X.reserved.length)

def r8ActualBankTransport (j : Fin 13) : R8ActualBank j ≃ R8NestedBank j :=
  let h := r8_bank_sizes j
  Equiv.sumCongr (Equiv.sumCongr (finCongr h.1) (finCongr h.2.1))
    (Equiv.sumCongr (finCongr h.2.2.1) (finCongr h.2.2.2))

noncomputable def r8ActualBankEquiv (j : Fin 13) : R8ActualBank j ≃ Fin 27 :=
  (r8ActualBankTransport j).trans (r8NestedBankEquiv j)

#print axioms r8ActualBankEquiv
end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169

/-- Raw middle readback, distinct from the surviving combination coordinate
whose actual middle is expanded by the donor frame. -/
def r8BankActualMiddle (s : Fin 13) : R8ActualBank s → Option ℕ :=
  let X := r8EmbeddingData s
  Sum.elim
    (Sum.elim (fun i : Fin X.units.length => some (X.base+X.units[i.val]))
              (fun _ : Fin X.survivors.length => none))
    (Sum.elim (fun i : Fin X.outside.length => some X.outside[i.val])
              (fun i : Fin X.reserved.length => some (X.succBase+X.reserved[i.val])))

theorem r8BankBind (s : Fin 13) : ∀ j : R8ActualBank s,
    r8BankActualMiddle s j =
      r8ReceiptMiddleLiteral s (r8BankToReceipt s (r8ActualBankTransport s j)) := by
  fin_cases s <;> decide +kernel

theorem r8BankBind_equiv (s : Fin 13) (j : R8ActualBank s) :
    r8BankActualMiddle s j = r8ReceiptMiddleLiteral s (r8ActualBankEquiv s j) :=
  r8BankBind s j

#print axioms r8BankBind_equiv
end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split172
noncomputable section

abbrev R8FrozenReceiverFrame := Fin 39 ⊕ Fin 27 ≃ Fin 66
abbrev R8FrozenSuccessorFrame (j : Fin 13) :=
  let X := r8EmbeddingData j
  Fin X.s ⊕ Fin (66-X.s) ≃ Fin 66
abbrev R8FrozenDonorFrame (j : Fin 13) :=
  let X := r8EmbeddingData j
  Fin (66-X.s) ⊕ Fin 13 ≃ Fin X.m

def r8NestedLiteral (j : Fin 13) (S : R8FrozenSuccessorFrame j)
    (D : R8FrozenReceiverFrame) (E : R8FrozenDonorFrame j) :
    Matrix (Fin 27) (Fin 27) (MvPolynomial (RawVar 593 66) ℂ) :=
  let X := r8EmbeddingData j
  let h := r8_embedding_ok j
  frozenNestedMatrix (r8FrozenLabels X h) S D E (r8UnitsEmb X h)
    (r8SurvivesEmb X h) X.cutoff (r8ActualBankEquiv j)

theorem r8_nested_literal_local (j : Fin 13) (S : R8FrozenSuccessorFrame j)
    (D : R8FrozenReceiverFrame) (E : R8FrozenDonorFrame j)
    (hSD : ∀ u v, outPart S u≠outPart D v) :
    ∃ p : RawVar 593 66 → ℂ, (r8NestedLiteral j S D E).map (eval p)=1 := by
  let X := r8EmbeddingData j
  let h := r8_embedding_ok j
  obtain ⟨p, hp, _, _⟩ := frozen_nested_vandermonde_local
    (r8FrozenLabels X h) S D E (r8UnitsEmb X h) (r8SurvivesEmb X h) X.cutoff
    (r8ActualBankEquiv j) hSD h.m_eq h.cutoff_lo h.cutoff_hi (r8_units_cutoff X h)
  exact ⟨p,hp⟩

/-- The two successor charts are frozen by width before any evaluation. -/
theorem r8SuccessorSize (j : Fin 13) : (r8EmbeddingData j).s≤66 := by
  fin_cases j <;> decide +kernel

def r8SuccessorAtWidth (D : R8FrozenReceiverFrame) (n : ℕ)
    (hn : n≤66) (hcap : 66-n≤39) : Fin n ⊕ Fin (66-n) ≃ Fin 66 :=
  Classical.choose (choose_fixed_successor_frame (b:=66) (s:=n) (t:=39)
    D (Nat.add_sub_of_le hn) hcap)

def r8FixedS (D : R8FrozenReceiverFrame) (j : Fin 13) : R8FrozenSuccessorFrame j :=
  r8SuccessorAtWidth D (r8EmbeddingData j).s (r8SuccessorSize j) (r8_embedding_ok j).width

theorem r8_fixed_disj (D : R8FrozenReceiverFrame) (j : Fin 13)
    (u : Fin (66-(r8EmbeddingData j).s)) (v : Fin 27) :
    outPart (r8FixedS D j) u≠outPart D v :=
  Classical.choose_spec (choose_fixed_successor_frame (b:=66) (s:=(r8EmbeddingData j).s)
    (t:=39) D (Nat.add_sub_of_le (r8SuccessorSize j)) (r8_embedding_ok j).width) u v

theorem r8_chart_shape (j : Fin 13) :
    let X := r8EmbeddingData j
    if X.base=237 then X.m=39 ∧ X.s=40 else X.m=40 ∧ X.s=39 := by
  fin_cases j <;> decide +kernel

def r8FixedE (E5 : Fin 27 ⊕ Fin 13 ≃ Fin 40) (E6 : Fin 26 ⊕ Fin 13 ≃ Fin 39)
    (j : Fin 13) : R8FrozenDonorFrame j :=
  if h : (r8EmbeddingData j).base=237 then
    let h' := if_pos h ▸ r8_chart_shape j
    (by change Fin (66-(r8EmbeddingData j).s) ⊕ Fin 13 ≃ Fin (r8EmbeddingData j).m; rw [h'.1,h'.2]; exact E6)
  else
    let h' := if_neg h ▸ r8_chart_shape j
    (by change Fin (66-(r8EmbeddingData j).s) ⊕ Fin 13 ≃ Fin (r8EmbeddingData j).m; rw [h'.1,h'.2]; exact E5)

#print axioms r8FixedE
#print axioms r8_fixed_disj

#print axioms r8_nested_literal_local
end
end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split159.Pilot RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split172
noncomputable section

def r8BankRawEval (s : Fin 13) (S : R8FrozenSuccessorFrame s)
    (E : R8FrozenDonorFrame s) (x : Params→ℂ) (j : R8ActualBank s) : Coords 66 :=
  let X := r8EmbeddingData s
  let h := r8_embedding_ok s
  fun k => eval x (nestedRow (r8FrozenLabels X h) S E
    (r8UnitsEmb X h) (r8SurvivesEmb X h) X.cutoff j k)

private theorem r8_receiver_labels (s : Fin 13) :
    (r8FrozenLabels (r8EmbeddingData s) (r8_embedding_ok s)).receiver=lab roster 8 := by
  apply Function.Embedding.ext
  intro i
  exact Fin.ext ((roster_number 8 i).symm)

/-- Rank witness columns are evaluated at the actual shared middle tuple, using
the exact receipt column order, without reusing the local witness coordinates. -/
theorem r8_nested_middle_projected (s : Fin 13) (S : R8FrozenSuccessorFrame s)
    (D : R8FrozenReceiverFrame) (E : R8FrozenDonorFrame s) (x : Params→ℂ) (j : Fin 27) :
    vecMul (r8BankRawEval s S E x ((r8ActualBankEquiv s).symm j))
      (literalHeadQuotient (s:=39) (b:=66) D (labels (midRaw x) (lab roster 8))) =
      ((r8NestedLiteral s S D E).map (eval x)).col j := by
  have h := frozen_nested_column
    (r8FrozenLabels (r8EmbeddingData s) (r8_embedding_ok s)) S D E
    (r8UnitsEmb (r8EmbeddingData s) (r8_embedding_ok s))
    (r8SurvivesEmb (r8EmbeddingData s) (r8_embedding_ok s))
    (r8EmbeddingData s).cutoff (r8ActualBankEquiv s) x j
  dsimp only at h
  rw [r8_receiver_labels] at h
  exact h

#print axioms r8_nested_middle_projected
end
end RectangularH3.SmallWide.Split169
