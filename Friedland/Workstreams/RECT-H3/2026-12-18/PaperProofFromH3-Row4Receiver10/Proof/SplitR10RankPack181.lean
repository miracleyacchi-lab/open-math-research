import Mathlib.Tactic.FinCases
import Mathlib.Logic.Equiv.Fin.Basic
import SplitFrozenNestedVandermonde172
import SplitFullChart165


namespace RectangularH3.SmallWide.Split169

def r10NestedSlots (s : Fin 14) : Fin 39 := (#[2,3,4,26,27,28,29,30,31,32,33,34,35,36] : Array (Fin 39))[s.val]!

def r10ReceiptMiddleLiteral (s : Fin 14) : Fin 27 → Option ℕ :=
  fun j => ((#[#[some 14,some 15,some 16,some 17,some 18,some 19,some 20,some 318,some 316,some 317,some 319,some 320,some 321,some 322,some 323,some 324,some 325,some 326,some 327,some 328,some 329,some 298,none,none,none,none,none],#[some 21,some 22,some 23,some 24,some 25,some 26,some 27,some 28,some 319,some 316,some 317,some 318,some 320,some 321,some 322,some 323,some 324,some 325,some 326,some 327,some 328,some 329,some 300,some 298,none,none,none],#[some 29,some 30,some 31,some 32,some 33,some 34,some 35,some 36,some 320,some 316,some 317,some 318,some 319,some 321,some 322,some 323,some 324,some 325,some 326,some 327,some 328,some 329,some 301,some 298,some 300,none,none],#[some 436,some 437,some 438,some 439,some 440,some 441,some 442,some 443,some 444,some 445,some 446,some 447,some 448,some 342,none,none,none,none,none,none,none,none,none,none,none,none,none],#[some 449,some 450,some 451,some 452,some 453,some 454,some 455,some 456,some 457,some 458,some 459,some 460,some 461,some 343,some 342,none,none,none,none,none,none,none,none,none,none,none,none],#[some 462,some 463,some 464,some 465,some 466,some 467,some 468,some 469,some 470,some 471,some 472,some 473,some 474,some 344,some 342,some 343,none,none,none,none,none,none,none,none,none,none,none],#[some 475,some 476,some 477,some 478,some 479,some 480,some 481,some 482,some 483,some 484,some 485,some 486,some 487,some 345,some 342,some 343,some 344,none,none,none,none,none,none,none,none,none,none],#[some 488,some 489,some 490,some 491,some 492,some 493,some 494,some 495,some 496,some 497,some 498,some 499,some 500,some 346,some 342,some 343,some 344,some 345,none,none,none,none,none,none,none,none,none],#[some 501,some 502,some 503,some 504,some 505,some 506,some 507,some 508,some 509,some 510,some 511,some 512,some 513,some 347,some 342,some 343,some 344,some 345,some 346,none,none,none,none,none,none,none,none],#[some 514,some 515,some 516,some 517,some 518,some 519,some 520,some 521,some 522,some 523,some 524,some 525,some 526,some 348,some 342,some 343,some 344,some 345,some 346,some 347,none,none,none,none,none,none,none],#[some 527,some 528,some 529,some 530,some 531,some 532,some 533,some 534,some 535,some 536,some 537,some 538,some 539,some 349,some 342,some 343,some 344,some 345,some 346,some 347,some 348,none,none,none,none,none,none],#[some 540,some 541,some 542,some 543,some 544,some 545,some 546,some 547,some 548,some 549,some 550,some 551,some 552,some 350,some 342,some 343,some 344,some 345,some 346,some 347,some 348,some 349,none,none,none,none,none],#[some 553,some 554,some 555,some 556,some 557,some 558,some 559,some 560,some 561,some 353,some 342,some 343,some 344,some 345,some 346,some 347,some 348,some 349,some 350,none,none,some 286,some 284,some 285,some 287,some 288,some 289],#[some 562,some 563,some 564,some 565,some 566,some 567,some 568,some 569,some 570,some 354,some 342,some 343,some 344,some 345,some 346,some 347,some 348,some 349,some 350,some 353,none,some 287,some 284,some 285,some 286,some 288,some 289]] : Array (Array (Option ℕ)))[s.val]!)[j.val]!

def r10NestedThird (s : Fin 14) : Fin 27 → Fin 593 :=
  fun j => ((#[#[14,15,16,17,18,19,20,318,318,318,318,318,318,318,318,318,318,318,318,318,318,298,298,298,298,298,298],#[21,22,23,24,25,26,27,28,319,319,319,319,319,319,319,319,319,319,319,319,319,319,300,300,300,300,300],#[29,30,31,32,33,34,35,36,320,320,320,320,320,320,320,320,320,320,320,320,320,320,301,301,301,301,301],#[436,437,438,439,440,441,442,443,444,445,446,447,448,342,342,342,342,342,342,342,342,342,342,342,342,342,342],#[449,450,451,452,453,454,455,456,457,458,459,460,461,343,343,343,343,343,343,343,343,343,343,343,343,343,343],#[462,463,464,465,466,467,468,469,470,471,472,473,474,344,344,344,344,344,344,344,344,344,344,344,344,344,344],#[475,476,477,478,479,480,481,482,483,484,485,486,487,345,345,345,345,345,345,345,345,345,345,345,345,345,345],#[488,489,490,491,492,493,494,495,496,497,498,499,500,346,346,346,346,346,346,346,346,346,346,346,346,346,346],#[501,502,503,504,505,506,507,508,509,510,511,512,513,347,347,347,347,347,347,347,347,347,347,347,347,347,347],#[514,515,516,517,518,519,520,521,522,523,524,525,526,348,348,348,348,348,348,348,348,348,348,348,348,348,348],#[527,528,529,530,531,532,533,534,535,536,537,538,539,349,349,349,349,349,349,349,349,349,349,349,349,349,349],#[540,541,542,543,544,545,546,547,548,549,550,551,552,350,350,350,350,350,350,350,350,350,350,350,350,350,350],#[553,554,555,556,557,558,559,560,561,353,353,353,353,353,353,353,353,353,353,353,353,286,286,286,286,286,286],#[562,563,564,565,566,567,568,569,570,354,354,354,354,354,354,354,354,354,354,354,354,287,287,287,287,287,287]] : Array (Array (Fin 593)))[s.val]!)[j.val]!

end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169

structure R10EmbeddingData where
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

def r10EmbeddingData : Fin 14 → R10EmbeddingData
  | 0 => ⟨40,39,276,316,14,[22],[8,9,10,11,12],[14,15,16,17,18,19,20],[2,0,1,3,4,5,6,7,8,9,10,11,12,13]⟩
  | 1 => ⟨40,39,276,316,14,[22,24],[10,11,12],[21,22,23,24,25,26,27,28],[3,0,1,2,4,5,6,7,8,9,10,11,12,13]⟩
  | 2 => ⟨40,39,276,316,14,[22,24,25],[11,12],[29,30,31,32,33,34,35,36],[4,0,1,2,3,5,6,7,8,9,10,11,12,13]⟩
  | 3 => ⟨39,40,316,355,26,[26],[0,1,2,3,4,5,6,7,8,9,10,11,12],[436,437,438,439,440,441,442,443,444,445,446,447,448],[]⟩
  | 4 => ⟨39,40,316,355,26,[26,27],[1,2,3,4,5,6,7,8,9,10,11,12],[449,450,451,452,453,454,455,456,457,458,459,460,461],[]⟩
  | 5 => ⟨39,40,316,355,26,[26,27,28],[2,3,4,5,6,7,8,9,10,11,12],[462,463,464,465,466,467,468,469,470,471,472,473,474],[]⟩
  | 6 => ⟨39,40,316,355,26,[26,27,28,29],[3,4,5,6,7,8,9,10,11,12],[475,476,477,478,479,480,481,482,483,484,485,486,487],[]⟩
  | 7 => ⟨39,40,316,355,26,[26,27,28,29,30],[4,5,6,7,8,9,10,11,12],[488,489,490,491,492,493,494,495,496,497,498,499,500],[]⟩
  | 8 => ⟨39,40,316,355,26,[26,27,28,29,30,31],[5,6,7,8,9,10,11,12],[501,502,503,504,505,506,507,508,509,510,511,512,513],[]⟩
  | 9 => ⟨39,40,316,355,26,[26,27,28,29,30,31,32],[6,7,8,9,10,11,12],[514,515,516,517,518,519,520,521,522,523,524,525,526],[]⟩
  | 10 => ⟨39,40,316,355,26,[26,27,28,29,30,31,32,33],[7,8,9,10,11,12],[527,528,529,530,531,532,533,534,535,536,537,538,539],[]⟩
  | 11 => ⟨39,40,316,355,26,[26,27,28,29,30,31,32,33,34],[8,9,10,11,12],[540,541,542,543,544,545,546,547,548,549,550,551,552],[]⟩
  | 12 => ⟨39,40,316,355,26,[26,27,28,29,30,31,32,33,34,37],[11,12],[553,554,555,556,557,558,559,560,561,286,284,285,287,288,289],[]⟩
  | 13 => ⟨39,40,316,355,26,[26,27,28,29,30,31,32,33,34,37,38],[12],[562,563,564,565,566,567,568,569,570,287,284,285,286,288,289],[]⟩
  | _ => default


/-- Ledger constraints checked once per actual seat, not pairwise across the large label set. -/
structure R10EmbeddingOK (X : R10EmbeddingData) : Prop where
  m_eq : (66-X.s)+13=X.m
  width : 66-X.s ≤ 39
  cutoff_lo : 13 ≤ X.cutoff
  cutoff_hi : X.cutoff ≤ X.m
  bank_sum : (X.units.length+X.survivors.length)+(X.outside.length+X.reserved.length)=27
  phys_bounds : X.base+X.m ≤ 593 ∧ X.succBase+X.s ≤ 593
  intervals :
    (X.base+X.m ≤ X.succBase ∨ X.succBase+X.s ≤ X.base) ∧
    (X.base+X.m ≤ 395 ∨ 434 ≤ X.base) ∧
    (X.succBase+X.s ≤ 395 ∨ 434 ≤ X.succBase)
  units_nd : X.units.Nodup
  survives_nd : X.survivors.Nodup
  outside_nd : X.outside.Nodup
  reserved_nd : X.reserved.Nodup
  units_ok : X.units.all (fun j => (X.cutoff≤j) && (j<X.m))=true
  survives_ok : X.survivors.all (fun j => j<13)=true
  outside_ok : X.outside.all (fun j => (j<593) &&
    ((j<X.base)||(X.base+X.m≤j)) &&
    ((j<X.succBase)||(X.succBase+X.s≤j)) &&
    ((j<395)||(434≤j)))=true
  reserved_ok : X.reserved.all (fun j => j<X.s)=true

set_option maxHeartbeats 3000000 in
theorem r10_embedding_ok (j : Fin 14) : R10EmbeddingOK (r10EmbeddingData j) := by
  fin_cases j <;> constructor <;> decide +kernel

private theorem get_mem_exact10 (L : List ℕ) (j : Fin L.length) : L[j.val] ∈ L :=
  List.getElem_mem j.isLt

def embedList10 (L : List ℕ) (n : ℕ) (hnd : L.Nodup)
    (h : ∀ j ∈ L, j<n) : Fin L.length ↪ Fin n where
  toFun j := ⟨L[j.val],h _ (get_mem_exact10 L j)⟩
  inj' := fun i j he => Fin.ext ((List.getElem_inj hnd).mp (congrArg Fin.val he))

theorem get_units_bounds10 (X : R10EmbeddingData) (h : R10EmbeddingOK X)
    (j : ℕ) (hj : j∈X.units) : X.cutoff≤j ∧ j<X.m := by
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using List.all_eq_true.mp h.units_ok j hj

theorem get_outside_bounds10 (X : R10EmbeddingData) (h : R10EmbeddingOK X)
    (j : ℕ) (hj : j∈X.outside) :
    ((j<593 ∧ (j<X.base ∨ X.base+X.m≤j)) ∧
      (j<X.succBase ∨ X.succBase+X.s≤j)) ∧
      (j<395 ∨ 434≤j) := by
  simpa only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] using List.all_eq_true.mp h.outside_ok j hj

def r10UnitsEmb (X : R10EmbeddingData) (h : R10EmbeddingOK X) : Fin X.units.length ↪ Fin X.m :=
  embedList10 X.units X.m h.units_nd fun j hj => (get_units_bounds10 X h j hj).2

theorem r10_units_cutoff (X : R10EmbeddingData) (h : R10EmbeddingOK X) (j : Fin X.units.length) :
    X.cutoff≤(r10UnitsEmb X h j).val :=
  (get_units_bounds10 X h _ (get_mem_exact10 X.units j)).1

def r10SurvivesEmb (X : R10EmbeddingData) (h : R10EmbeddingOK X) :
    Fin X.survivors.length ↪ Fin 13 :=
  embedList10 X.survivors 13 h.survives_nd fun j hj => by
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp h.survives_ok j hj

def r10ReservedEmb (X : R10EmbeddingData) (h : R10EmbeddingOK X) :
    Fin X.reserved.length ↪ Fin X.s :=
  embedList10 X.reserved X.s h.reserved_nd fun j hj => by
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp h.reserved_ok j hj

def r10OutsideEmb (X : R10EmbeddingData) (h : R10EmbeddingOK X) :
    Fin X.outside.length ↪ Fin 593 :=
  embedList10 X.outside 593 h.outside_nd fun j hj => (get_outside_bounds10 X h j hj).1.1.1

#print axioms r10_embedding_ok
#print axioms r10UnitsEmb
end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169

private def offset593 {n : ℕ} (a : ℕ) (h : a+n≤593) : Fin n ↪ Fin 593 where
  toFun j := ⟨a+j.val, by have := j.isLt; omega⟩
  inj' := by
    intro i j e
    exact Fin.ext (by have e' := congrArg Fin.val e; change a+i.val=a+j.val at e'; omega)

private theorem offset593_val {n : ℕ} (a : ℕ) (h : a+n≤593) (j : Fin n) :
    (offset593 a h j).val=a+j.val := rfl

theorem r10OutsideMembership (X : R10EmbeddingData) (h : R10EmbeddingOK X) (j : Fin X.outside.length) :
    (r10OutsideEmb X h j).val∈X.outside := List.getElem_mem j.isLt

def r10FrozenLabels (X : R10EmbeddingData) (h : R10EmbeddingOK X) :
    RectangularH3.SmallWide.Split172.Labels 593 X.m X.s 39 X.outside.length X.reserved.length where
  donor := offset593 X.base h.phys_bounds.1
  successor := offset593 X.succBase h.phys_bounds.2
  receiver := offset593 395 (by decide)
  ordinary := r10OutsideEmb X h
  reserved := r10ReservedEmb X h
  distinct := by
    rintro (i|(i|(i|i))) (j|(j|(j|j))) e
    all_goals simp only [Sum.elim_inl,Sum.elim_inr] at e
    all_goals have z := congrArg Fin.val e
    all_goals try simp only [offset593_val] at z
    all_goals have hi := i.isLt; have hj := j.isLt
    all_goals obtain ⟨a,b,c⟩ := h.intervals
    all_goals try have oi := get_outside_bounds10 X h _ (r10OutsideMembership X h i)
    all_goals try have oj := get_outside_bounds10 X h _ (r10OutsideMembership X h j)
    all_goals try simp only [Sum.inl.injEq,Sum.inr.injEq]
    all_goals
      first
      | exact Fin.ext (by omega)
      | exact (r10OutsideEmb X h).injective e
      | exfalso; omega

#print axioms r10FrozenLabels
end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169

def r10DonorUnitBank (s : Fin 14) : Array (Fin 27) :=
  (#[#[21],#[23,22],#[23,24,22],#[13],#[14,13],#[14,15,13],#[14,15,16,13],#[14,15,16,17,13],#[14,15,16,17,18,13],#[14,15,16,17,18,19,13],#[14,15,16,17,18,19,20,13],#[14,15,16,17,18,19,20,21,13],#[10,11,12,13,14,15,16,17,18,9],#[10,11,12,13,14,15,16,17,18,19,9]] : Array (Array (Fin 27)))[s.val]!

def r10DonorSurvivorBank (s : Fin 14) : Array (Fin 27) :=
  (#[#[22,23,24,25,26],#[24,25,26],#[25,26],#[14,15,16,17,18,19,20,21,22,23,24,25,26],#[15,16,17,18,19,20,21,22,23,24,25,26],#[16,17,18,19,20,21,22,23,24,25,26],#[17,18,19,20,21,22,23,24,25,26],#[18,19,20,21,22,23,24,25,26],#[19,20,21,22,23,24,25,26],#[20,21,22,23,24,25,26],#[21,22,23,24,25,26],#[22,23,24,25,26],#[19,20],#[20]] : Array (Array (Fin 27)))[s.val]!

def r10ExternalBank (s : Fin 14) : Array (Fin 27) :=
  (#[#[0,1,2,3,4,5,6],#[0,1,2,3,4,5,6,7],#[0,1,2,3,4,5,6,7],#[0,1,2,3,4,5,6,7,8,9,10,11,12],#[0,1,2,3,4,5,6,7,8,9,10,11,12],#[0,1,2,3,4,5,6,7,8,9,10,11,12],#[0,1,2,3,4,5,6,7,8,9,10,11,12],#[0,1,2,3,4,5,6,7,8,9,10,11,12],#[0,1,2,3,4,5,6,7,8,9,10,11,12],#[0,1,2,3,4,5,6,7,8,9,10,11,12],#[0,1,2,3,4,5,6,7,8,9,10,11,12],#[0,1,2,3,4,5,6,7,8,9,10,11,12],#[0,1,2,3,4,5,6,7,8,21,22,23,24,25,26],#[0,1,2,3,4,5,6,7,8,21,22,23,24,25,26]] : Array (Array (Fin 27)))[s.val]!

def r10ReservedBank (s : Fin 14) : Array (Fin 27) :=
  (#[#[7,8,9,10,11,12,13,14,15,16,17,18,19,20],#[8,9,10,11,12,13,14,15,16,17,18,19,20,21],#[8,9,10,11,12,13,14,15,16,17,18,19,20,21],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[]] : Array (Array (Fin 27)))[s.val]!


abbrev R10NestedBank (s : Fin 14) :=
  (Fin (r10DonorUnitBank s).size ⊕ Fin (r10DonorSurvivorBank s).size) ⊕
    (Fin (r10ExternalBank s).size ⊕ Fin (r10ReservedBank s).size)

def r10BankToReceipt (s : Fin 14) : R10NestedBank s → Fin 27 :=
  Sum.elim (Sum.elim (fun i => (r10DonorUnitBank s)[i.val])
                    (fun i => (r10DonorSurvivorBank s)[i.val]))
           (Sum.elim (fun i => (r10ExternalBank s)[i.val])
                    (fun i => (r10ReservedBank s)[i.val]))

set_option maxHeartbeats 3000000 in
theorem r10BankBijective (s : Fin 14) : Function.Bijective (r10BankToReceipt s) := by
  unfold Function.Bijective Function.Injective Function.Surjective
  fin_cases s <;> decide +kernel

noncomputable def r10NestedBankEquiv (s : Fin 14) : R10NestedBank s ≃ Fin 27 :=
  Equiv.ofBijective (r10BankToReceipt s) (r10BankBijective s)

/-- A banked rank chart may use this exact order (rather than a new chart).
The direction of the equivalence is bank to physical receipt. -/
def r10BankThird (s : Fin 14) (j : R10NestedBank s) : Fin 593 :=
  r10NestedThird s (r10BankToReceipt s j)

def r10BankMiddle (s : Fin 14) (j : R10NestedBank s) : Option ℕ :=
  r10ReceiptMiddleLiteral s (r10BankToReceipt s j)

#print axioms r10BankBijective
#print axioms r10NestedBankEquiv
end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169

theorem r10_bank_sizes (j : Fin 14) :
    let X := r10EmbeddingData j
    X.units.length = (r10DonorUnitBank j).size ∧
    X.survivors.length = (r10DonorSurvivorBank j).size ∧
    X.outside.length = (r10ExternalBank j).size ∧
    X.reserved.length = (r10ReservedBank j).size := by
  fin_cases j <;> decide +kernel

abbrev R10ActualBank (j : Fin 14) :=
  let X := r10EmbeddingData j
  (Fin X.units.length ⊕ Fin X.survivors.length) ⊕
    (Fin X.outside.length ⊕ Fin X.reserved.length)

def r10ActualBankTransport (j : Fin 14) : R10ActualBank j ≃ R10NestedBank j :=
  let h := r10_bank_sizes j
  Equiv.sumCongr (Equiv.sumCongr (finCongr h.1) (finCongr h.2.1))
    (Equiv.sumCongr (finCongr h.2.2.1) (finCongr h.2.2.2))

noncomputable def r10ActualBankEquiv (j : Fin 14) : R10ActualBank j ≃ Fin 27 :=
  (r10ActualBankTransport j).trans (r10NestedBankEquiv j)

#print axioms r10ActualBankEquiv
end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169

/-- Raw middle readback, distinct from the surviving combination coordinate
whose actual middle is expanded by the donor frame. -/
def r10BankActualMiddle (s : Fin 14) : R10ActualBank s → Option ℕ :=
  let X := r10EmbeddingData s
  Sum.elim
    (Sum.elim (fun i : Fin X.units.length => some (X.base+X.units[i.val]))
              (fun _ : Fin X.survivors.length => none))
    (Sum.elim (fun i : Fin X.outside.length => some X.outside[i.val])
              (fun i : Fin X.reserved.length => some (X.succBase+X.reserved[i.val])))

theorem r10BankBind (s : Fin 14) : ∀ j : R10ActualBank s,
    r10BankActualMiddle s j =
      r10ReceiptMiddleLiteral s (r10BankToReceipt s (r10ActualBankTransport s j)) := by
  fin_cases s <;> decide +kernel

theorem r10BankBind_equiv (s : Fin 14) (j : R10ActualBank s) :
    r10BankActualMiddle s j = r10ReceiptMiddleLiteral s (r10ActualBankEquiv s j) :=
  r10BankBind s j

#print axioms r10BankBind_equiv
end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split172
noncomputable section

abbrev R10FrozenReceiverFrame := Fin 39 ⊕ Fin 27 ≃ Fin 66
abbrev R10FrozenSuccessorFrame (j : Fin 14) :=
  let X := r10EmbeddingData j
  Fin X.s ⊕ Fin (66-X.s) ≃ Fin 66
abbrev R10FrozenDonorFrame (j : Fin 14) :=
  let X := r10EmbeddingData j
  Fin (66-X.s) ⊕ Fin 13 ≃ Fin X.m

def r10NestedLiteral (j : Fin 14) (S : R10FrozenSuccessorFrame j)
    (D : R10FrozenReceiverFrame) (E : R10FrozenDonorFrame j) :
    Matrix (Fin 27) (Fin 27) (MvPolynomial (RawVar 593 66) ℂ) :=
  let X := r10EmbeddingData j
  let h := r10_embedding_ok j
  frozenNestedMatrix (r10FrozenLabels X h) S D E (r10UnitsEmb X h)
    (r10SurvivesEmb X h) X.cutoff (r10ActualBankEquiv j)

theorem r10_nested_literal_local (j : Fin 14) (S : R10FrozenSuccessorFrame j)
    (D : R10FrozenReceiverFrame) (E : R10FrozenDonorFrame j)
    (hSD : ∀ u v, outPart S u≠outPart D v) :
    ∃ p : RawVar 593 66 → ℂ, (r10NestedLiteral j S D E).map (eval p)=1 := by
  let X := r10EmbeddingData j
  let h := r10_embedding_ok j
  obtain ⟨p, hp, _, _⟩ := frozen_nested_vandermonde_local
    (r10FrozenLabels X h) S D E (r10UnitsEmb X h) (r10SurvivesEmb X h) X.cutoff
    (r10ActualBankEquiv j) hSD h.m_eq h.cutoff_lo h.cutoff_hi (r10_units_cutoff X h)
  exact ⟨p,hp⟩

/-- The two successor charts are frozen by width before any evaluation. -/
theorem r10SuccessorSize (j : Fin 14) : (r10EmbeddingData j).s≤66 := by
  fin_cases j <;> decide +kernel

def r10SuccessorAtWidth (D : R10FrozenReceiverFrame) (n : ℕ)
    (hn : n≤66) (hcap : 66-n≤39) : Fin n ⊕ Fin (66-n) ≃ Fin 66 :=
  Classical.choose (choose_fixed_successor_frame (b:=66) (s:=n) (t:=39)
    D (Nat.add_sub_of_le hn) hcap)

def r10FixedS (D : R10FrozenReceiverFrame) (j : Fin 14) : R10FrozenSuccessorFrame j :=
  r10SuccessorAtWidth D (r10EmbeddingData j).s (r10SuccessorSize j) (r10_embedding_ok j).width

theorem r10_fixed_disj (D : R10FrozenReceiverFrame) (j : Fin 14)
    (u : Fin (66-(r10EmbeddingData j).s)) (v : Fin 27) :
    outPart (r10FixedS D j) u≠outPart D v :=
  Classical.choose_spec (choose_fixed_successor_frame (b:=66) (s:=(r10EmbeddingData j).s)
    (t:=39) D (Nat.add_sub_of_le (r10SuccessorSize j)) (r10_embedding_ok j).width) u v

theorem r10_chart_shape (j : Fin 14) :
    let X := r10EmbeddingData j
    if X.base=316 then X.m=39 ∧ X.s=40 else X.m=40 ∧ X.s=39 := by
  fin_cases j <;> decide +kernel

def r10FixedE (E7 : Fin 27 ⊕ Fin 13 ≃ Fin 40) (E8 : Fin 26 ⊕ Fin 13 ≃ Fin 39)
    (j : Fin 14) : R10FrozenDonorFrame j :=
  if h : (r10EmbeddingData j).base=316 then
    let h' := if_pos h ▸ r10_chart_shape j
    (by change Fin (66-(r10EmbeddingData j).s) ⊕ Fin 13 ≃ Fin (r10EmbeddingData j).m; rw [h'.1,h'.2]; exact E8)
  else
    let h' := if_neg h ▸ r10_chart_shape j
    (by change Fin (66-(r10EmbeddingData j).s) ⊕ Fin 13 ≃ Fin (r10EmbeddingData j).m; rw [h'.1,h'.2]; exact E7)

#print axioms r10FixedE
#print axioms r10_fixed_disj

#print axioms r10_nested_literal_local
end
end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split159.Pilot RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split172
noncomputable section

def r10BankRawEval (s : Fin 14) (S : R10FrozenSuccessorFrame s)
    (E : R10FrozenDonorFrame s) (x : Params→ℂ) (j : R10ActualBank s) : Coords 66 :=
  let X := r10EmbeddingData s
  let h := r10_embedding_ok s
  fun k => eval x (nestedRow (r10FrozenLabels X h) S E
    (r10UnitsEmb X h) (r10SurvivesEmb X h) X.cutoff j k)

private theorem r10_receiver_labels (s : Fin 14) :
    (r10FrozenLabels (r10EmbeddingData s) (r10_embedding_ok s)).receiver=lab roster 10 := by
  apply Function.Embedding.ext
  intro i
  exact Fin.ext ((roster_number 10 i).symm)

/-- Rank witness columns are evaluated at the actual shared middle tuple, using
the exact receipt column order, without reusing the local witness coordinates. -/
theorem r10_nested_middle_projected (s : Fin 14) (S : R10FrozenSuccessorFrame s)
    (D : R10FrozenReceiverFrame) (E : R10FrozenDonorFrame s) (x : Params→ℂ) (j : Fin 27) :
    vecMul (r10BankRawEval s S E x ((r10ActualBankEquiv s).symm j))
      (literalHeadQuotient (s:=39) (b:=66) D (labels (midRaw x) (lab roster 10))) =
      ((r10NestedLiteral s S D E).map (eval x)).col j := by
  have h := frozen_nested_column
    (r10FrozenLabels (r10EmbeddingData s) (r10_embedding_ok s)) S D E
    (r10UnitsEmb (r10EmbeddingData s) (r10_embedding_ok s))
    (r10SurvivesEmb (r10EmbeddingData s) (r10_embedding_ok s))
    (r10EmbeddingData s).cutoff (r10ActualBankEquiv s) x j
  dsimp only at h
  rw [r10_receiver_labels] at h
  exact h

#print axioms r10_nested_middle_projected
end
end RectangularH3.SmallWide.Split169
