import Mathlib.Tactic.FinCases
import Mathlib.Logic.Equiv.Fin.Basic
import SplitFrozenNestedVandermonde172
import SplitFullChart165


namespace RectangularH3.SmallWide.Split169

def r12NestedSlots (s : Fin 16) : Fin 39 := (#[5,6,7,26,27,28,29,30,31,32,33,34,35,36,37,38] : Array (Fin 39))[s.val]!

def r12ReceiptMiddleLiteral (s : Fin 16) : Fin 27 → Option ℕ :=
  fun j => ((#[#[some 40,some 41,some 42,some 43,some 44,some 45,some 46,some 47,some 400,some 395,some 396,some 397,some 398,some 399,some 401,some 402,some 403,some 404,some 405,some 406,some 407,some 408,some 378,none,none,none,none],#[some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 401,some 395,some 396,some 397,some 398,some 399,some 400,some 402,some 403,some 404,some 405,some 406,some 407,some 408,some 379,some 378,none,none,none],#[some 56,some 57,some 58,some 59,some 60,some 61,some 62,some 63,some 402,some 395,some 396,some 397,some 398,some 399,some 400,some 401,some 403,some 404,some 405,some 406,some 407,some 408,some 380,some 378,some 379,none,none],#[some 280,some 281,some 282,some 283,some 284,some 285,some 286,some 287,some 288,some 289,some 290,some 291,some 292,some 421,none,none,none,none,none,none,none,none,none,none,none,none,none],#[some 293,some 294,some 295,some 296,some 297,some 298,some 299,some 300,some 301,some 302,some 303,some 304,some 305,some 422,some 421,none,none,none,none,none,none,none,none,none,none,none,none],#[some 306,some 307,some 308,some 309,some 310,some 311,some 312,some 313,some 314,some 315,some 316,some 317,some 318,some 423,some 421,some 422,none,none,none,none,none,none,none,none,none,none,none],#[some 319,some 320,some 321,some 322,some 323,some 324,some 325,some 326,some 327,some 328,some 329,some 330,some 331,some 424,some 421,some 422,some 423,none,none,none,none,none,none,none,none,none,none],#[some 332,some 333,some 334,some 335,some 336,some 337,some 338,some 339,some 340,some 341,some 342,some 343,some 344,some 425,some 421,some 422,some 423,some 424,none,none,none,none,none,none,none,none,none],#[some 345,some 346,some 347,some 348,some 349,some 350,some 351,some 352,some 353,some 354,some 381,some 382,some 383,some 426,some 421,some 422,some 423,some 424,some 425,none,none,none,none,none,none,none,none],#[some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 391,some 392,some 393,some 394,some 513,some 514,some 427,some 421,some 422,some 423,some 424,some 425,some 426,none,none,none,none,none,none,none],#[some 515,some 516,some 517,some 518,some 519,some 520,some 521,some 522,some 523,some 524,some 525,some 526,some 527,some 428,some 421,some 422,some 423,some 424,some 425,some 426,some 427,none,none,none,none,none,none],#[some 528,some 529,some 530,some 531,some 532,some 533,some 534,some 535,some 536,some 537,some 538,some 539,some 540,some 429,some 421,some 422,some 423,some 424,some 425,some 426,some 427,some 428,none,none,none,none,none],#[some 541,some 542,some 543,some 544,some 545,some 546,some 547,some 548,some 549,some 550,some 551,some 552,some 553,some 430,some 421,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,none,none,none,none],#[some 554,some 555,some 556,some 557,some 558,some 559,some 560,some 561,some 562,some 563,some 564,some 565,some 566,some 431,some 421,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,none,none,none],#[some 567,some 568,some 569,some 570,some 571,some 572,some 573,some 574,some 575,some 576,some 577,some 578,some 579,some 432,some 421,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,none,none],#[some 580,some 581,some 582,some 583,some 584,some 585,some 586,some 587,some 588,some 589,some 590,some 591,some 592,some 433,some 421,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,none]] : Array (Array (Option ℕ)))[s.val]!)[j.val]!

def r12NestedThird (s : Fin 16) : Fin 27 → Fin 593 :=
  fun j => ((#[#[40,41,42,43,44,45,46,47,400,400,400,400,400,400,400,400,400,400,400,400,400,400,378,378,378,378,378],#[48,49,50,51,52,53,54,55,401,401,401,401,401,401,401,401,401,401,401,401,401,401,379,379,379,379,379],#[56,57,58,59,60,61,62,63,402,402,402,402,402,402,402,402,402,402,402,402,402,402,380,380,380,380,380],#[280,281,282,283,284,285,286,287,288,289,290,291,292,421,421,421,421,421,421,421,421,421,421,421,421,421,421],#[293,294,295,296,297,298,299,300,301,302,303,304,305,422,422,422,422,422,422,422,422,422,422,422,422,422,422],#[306,307,308,309,310,311,312,313,314,315,316,317,318,423,423,423,423,423,423,423,423,423,423,423,423,423,423],#[319,320,321,322,323,324,325,326,327,328,329,330,331,424,424,424,424,424,424,424,424,424,424,424,424,424,424],#[332,333,334,335,336,337,338,339,340,341,342,343,344,425,425,425,425,425,425,425,425,425,425,425,425,425,425],#[345,346,347,348,349,350,351,352,353,354,381,382,383,426,426,426,426,426,426,426,426,426,426,426,426,426,426],#[384,385,386,387,388,389,390,391,392,393,394,513,514,427,427,427,427,427,427,427,427,427,427,427,427,427,427],#[515,516,517,518,519,520,521,522,523,524,525,526,527,428,428,428,428,428,428,428,428,428,428,428,428,428,428],#[528,529,530,531,532,533,534,535,536,537,538,539,540,429,429,429,429,429,429,429,429,429,429,429,429,429,429],#[541,542,543,544,545,546,547,548,549,550,551,552,553,430,430,430,430,430,430,430,430,430,430,430,430,430,430],#[554,555,556,557,558,559,560,561,562,563,564,565,566,431,431,431,431,431,431,431,431,431,431,431,431,431,431],#[567,568,569,570,571,572,573,574,575,576,577,578,579,432,432,432,432,432,432,432,432,432,432,432,432,432,432],#[580,581,582,583,584,585,586,587,588,589,590,591,592,433,433,433,433,433,433,433,433,433,433,433,433,433,433]] : Array (Array (Fin 593)))[s.val]!)[j.val]!

end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169

structure R12EmbeddingData where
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

def r12EmbeddingData : Fin 16 → R12EmbeddingData
  | 0 => ⟨40,39,355,395,14,[23],[9,10,11,12],[40,41,42,43,44,45,46,47],[5,0,1,2,3,4,6,7,8,9,10,11,12,13]⟩
  | 1 => ⟨40,39,355,395,14,[23,24],[10,11,12],[48,49,50,51,52,53,54,55],[6,0,1,2,3,4,5,7,8,9,10,11,12,13]⟩
  | 2 => ⟨40,39,355,395,14,[23,24,25],[11,12],[56,57,58,59,60,61,62,63],[7,0,1,2,3,4,5,6,8,9,10,11,12,13]⟩
  | 3 => ⟨39,40,395,434,26,[26],[0,1,2,3,4,5,6,7,8,9,10,11,12],[280,281,282,283,284,285,286,287,288,289,290,291,292],[]⟩
  | 4 => ⟨39,40,395,434,26,[26,27],[1,2,3,4,5,6,7,8,9,10,11,12],[293,294,295,296,297,298,299,300,301,302,303,304,305],[]⟩
  | 5 => ⟨39,40,395,434,26,[26,27,28],[2,3,4,5,6,7,8,9,10,11,12],[306,307,308,309,310,311,312,313,314,315,316,317,318],[]⟩
  | 6 => ⟨39,40,395,434,26,[26,27,28,29],[3,4,5,6,7,8,9,10,11,12],[319,320,321,322,323,324,325,326,327,328,329,330,331],[]⟩
  | 7 => ⟨39,40,395,434,26,[26,27,28,29,30],[4,5,6,7,8,9,10,11,12],[332,333,334,335,336,337,338,339,340,341,342,343,344],[]⟩
  | 8 => ⟨39,40,395,434,26,[26,27,28,29,30,31],[5,6,7,8,9,10,11,12],[345,346,347,348,349,350,351,352,353,354,381,382,383],[]⟩
  | 9 => ⟨39,40,395,434,26,[26,27,28,29,30,31,32],[6,7,8,9,10,11,12],[384,385,386,387,388,389,390,391,392,393,394,513,514],[]⟩
  | 10 => ⟨39,40,395,434,26,[26,27,28,29,30,31,32,33],[7,8,9,10,11,12],[515,516,517,518,519,520,521,522,523,524,525,526,527],[]⟩
  | 11 => ⟨39,40,395,434,26,[26,27,28,29,30,31,32,33,34],[8,9,10,11,12],[528,529,530,531,532,533,534,535,536,537,538,539,540],[]⟩
  | 12 => ⟨39,40,395,434,26,[26,27,28,29,30,31,32,33,34,35],[9,10,11,12],[541,542,543,544,545,546,547,548,549,550,551,552,553],[]⟩
  | 13 => ⟨39,40,395,434,26,[26,27,28,29,30,31,32,33,34,35,36],[10,11,12],[554,555,556,557,558,559,560,561,562,563,564,565,566],[]⟩
  | 14 => ⟨39,40,395,434,26,[26,27,28,29,30,31,32,33,34,35,36,37],[11,12],[567,568,569,570,571,572,573,574,575,576,577,578,579],[]⟩
  | 15 => ⟨39,40,395,434,26,[26,27,28,29,30,31,32,33,34,35,36,37,38],[12],[580,581,582,583,584,585,586,587,588,589,590,591,592],[]⟩
  | _ => default


/-- Ledger constraints checked once per actual seat, not pairwise across the large label set. -/
structure R12EmbeddingOK (X : R12EmbeddingData) : Prop where
  m_eq : (66-X.s)+13=X.m
  width : 66-X.s ≤ 39
  cutoff_lo : 13 ≤ X.cutoff
  cutoff_hi : X.cutoff ≤ X.m
  bank_sum : (X.units.length+X.survivors.length)+(X.outside.length+X.reserved.length)=27
  phys_bounds : X.base+X.m ≤ 593 ∧ X.succBase+X.s ≤ 593
  intervals :
    (X.base+X.m ≤ X.succBase ∨ X.succBase+X.s ≤ X.base) ∧
    (X.base+X.m ≤ 474 ∨ 513 ≤ X.base) ∧
    (X.succBase+X.s ≤ 474 ∨ 513 ≤ X.succBase)
  units_nd : X.units.Nodup
  survives_nd : X.survivors.Nodup
  outside_nd : X.outside.Nodup
  reserved_nd : X.reserved.Nodup
  units_ok : X.units.all (fun j => (X.cutoff≤j) && (j<X.m))=true
  survives_ok : X.survivors.all (fun j => j<13)=true
  outside_ok : X.outside.all (fun j => (j<593) &&
    ((j<X.base)||(X.base+X.m≤j)) &&
    ((j<X.succBase)||(X.succBase+X.s≤j)) &&
    ((j<474)||(513≤j)))=true
  reserved_ok : X.reserved.all (fun j => j<X.s)=true

set_option maxHeartbeats 3000000 in
theorem r12_embedding_ok (j : Fin 16) : R12EmbeddingOK (r12EmbeddingData j) := by
  fin_cases j <;> constructor <;> decide +kernel

private theorem get_mem_exact12 (L : List ℕ) (j : Fin L.length) : L[j.val] ∈ L :=
  List.getElem_mem j.isLt

def embedList12 (L : List ℕ) (n : ℕ) (hnd : L.Nodup)
    (h : ∀ j ∈ L, j<n) : Fin L.length ↪ Fin n where
  toFun j := ⟨L[j.val],h _ (get_mem_exact12 L j)⟩
  inj' := fun i j he => Fin.ext ((List.getElem_inj hnd).mp (congrArg Fin.val he))

theorem get_units_bounds12 (X : R12EmbeddingData) (h : R12EmbeddingOK X)
    (j : ℕ) (hj : j∈X.units) : X.cutoff≤j ∧ j<X.m := by
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using List.all_eq_true.mp h.units_ok j hj

theorem get_outside_bounds12 (X : R12EmbeddingData) (h : R12EmbeddingOK X)
    (j : ℕ) (hj : j∈X.outside) :
    ((j<593 ∧ (j<X.base ∨ X.base+X.m≤j)) ∧
      (j<X.succBase ∨ X.succBase+X.s≤j)) ∧
      (j<474 ∨ 513≤j) := by
  simpa only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] using List.all_eq_true.mp h.outside_ok j hj

def r12UnitsEmb (X : R12EmbeddingData) (h : R12EmbeddingOK X) : Fin X.units.length ↪ Fin X.m :=
  embedList12 X.units X.m h.units_nd fun j hj => (get_units_bounds12 X h j hj).2

theorem r12_units_cutoff (X : R12EmbeddingData) (h : R12EmbeddingOK X) (j : Fin X.units.length) :
    X.cutoff≤(r12UnitsEmb X h j).val :=
  (get_units_bounds12 X h _ (get_mem_exact12 X.units j)).1

def r12SurvivesEmb (X : R12EmbeddingData) (h : R12EmbeddingOK X) :
    Fin X.survivors.length ↪ Fin 13 :=
  embedList12 X.survivors 13 h.survives_nd fun j hj => by
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp h.survives_ok j hj

def r12ReservedEmb (X : R12EmbeddingData) (h : R12EmbeddingOK X) :
    Fin X.reserved.length ↪ Fin X.s :=
  embedList12 X.reserved X.s h.reserved_nd fun j hj => by
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp h.reserved_ok j hj

def r12OutsideEmb (X : R12EmbeddingData) (h : R12EmbeddingOK X) :
    Fin X.outside.length ↪ Fin 593 :=
  embedList12 X.outside 593 h.outside_nd fun j hj => (get_outside_bounds12 X h j hj).1.1.1

#print axioms r12_embedding_ok
#print axioms r12UnitsEmb
end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169

private def offset593 {n : ℕ} (a : ℕ) (h : a+n≤593) : Fin n ↪ Fin 593 where
  toFun j := ⟨a+j.val, by have := j.isLt; omega⟩
  inj' := by
    intro i j e
    exact Fin.ext (by have e' := congrArg Fin.val e; change a+i.val=a+j.val at e'; omega)

private theorem offset593_val {n : ℕ} (a : ℕ) (h : a+n≤593) (j : Fin n) :
    (offset593 a h j).val=a+j.val := rfl

theorem r12OutsideMembership (X : R12EmbeddingData) (h : R12EmbeddingOK X) (j : Fin X.outside.length) :
    (r12OutsideEmb X h j).val∈X.outside := List.getElem_mem j.isLt

def r12FrozenLabels (X : R12EmbeddingData) (h : R12EmbeddingOK X) :
    RectangularH3.SmallWide.Split172.Labels 593 X.m X.s 39 X.outside.length X.reserved.length where
  donor := offset593 X.base h.phys_bounds.1
  successor := offset593 X.succBase h.phys_bounds.2
  receiver := offset593 474 (by decide)
  ordinary := r12OutsideEmb X h
  reserved := r12ReservedEmb X h
  distinct := by
    rintro (i|(i|(i|i))) (j|(j|(j|j))) e
    all_goals simp only [Sum.elim_inl,Sum.elim_inr] at e
    all_goals have z := congrArg Fin.val e
    all_goals try simp only [offset593_val] at z
    all_goals have hi := i.isLt; have hj := j.isLt
    all_goals obtain ⟨a,b,c⟩ := h.intervals
    all_goals try have oi := get_outside_bounds12 X h _ (r12OutsideMembership X h i)
    all_goals try have oj := get_outside_bounds12 X h _ (r12OutsideMembership X h j)
    all_goals try simp only [Sum.inl.injEq,Sum.inr.injEq]
    all_goals
      first
      | exact Fin.ext (by omega)
      | exact (r12OutsideEmb X h).injective e
      | exfalso; omega

#print axioms r12FrozenLabels
end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169

def r12DonorUnitBank (s : Fin 16) : Array (Fin 27) :=
  (#[#[22],#[23,22],#[23,24,22],#[13],#[14,13],#[14,15,13],#[14,15,16,13],#[14,15,16,17,13],#[14,15,16,17,18,13],#[14,15,16,17,18,19,13],#[14,15,16,17,18,19,20,13],#[14,15,16,17,18,19,20,21,13],#[14,15,16,17,18,19,20,21,22,13],#[14,15,16,17,18,19,20,21,22,23,13],#[14,15,16,17,18,19,20,21,22,23,24,13],#[14,15,16,17,18,19,20,21,22,23,24,25,13]] : Array (Array (Fin 27)))[s.val]!

def r12DonorSurvivorBank (s : Fin 16) : Array (Fin 27) :=
  (#[#[23,24,25,26],#[24,25,26],#[25,26],#[14,15,16,17,18,19,20,21,22,23,24,25,26],#[15,16,17,18,19,20,21,22,23,24,25,26],#[16,17,18,19,20,21,22,23,24,25,26],#[17,18,19,20,21,22,23,24,25,26],#[18,19,20,21,22,23,24,25,26],#[19,20,21,22,23,24,25,26],#[20,21,22,23,24,25,26],#[21,22,23,24,25,26],#[22,23,24,25,26],#[23,24,25,26],#[24,25,26],#[25,26],#[26]] : Array (Array (Fin 27)))[s.val]!

def r12ExternalBank (s : Fin 16) : Array (Fin 27) :=
  (#[#[0,1,2,3,4,5,6,7],#[0,1,2,3,4,5,6,7],#[0,1,2,3,4,5,6,7],#[0,1,2,3,4,5,6,7,8,9,10,11,12],#[0,1,2,3,4,5,6,7,8,9,10,11,12],#[0,1,2,3,4,5,6,7,8,9,10,11,12],#[0,1,2,3,4,5,6,7,8,9,10,11,12],#[0,1,2,3,4,5,6,7,8,9,10,11,12],#[0,1,2,3,4,5,6,7,8,9,10,11,12],#[0,1,2,3,4,5,6,7,8,9,10,11,12],#[0,1,2,3,4,5,6,7,8,9,10,11,12],#[0,1,2,3,4,5,6,7,8,9,10,11,12],#[0,1,2,3,4,5,6,7,8,9,10,11,12],#[0,1,2,3,4,5,6,7,8,9,10,11,12],#[0,1,2,3,4,5,6,7,8,9,10,11,12],#[0,1,2,3,4,5,6,7,8,9,10,11,12]] : Array (Array (Fin 27)))[s.val]!

def r12ReservedBank (s : Fin 16) : Array (Fin 27) :=
  (#[#[8,9,10,11,12,13,14,15,16,17,18,19,20,21],#[8,9,10,11,12,13,14,15,16,17,18,19,20,21],#[8,9,10,11,12,13,14,15,16,17,18,19,20,21],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[]] : Array (Array (Fin 27)))[s.val]!


abbrev R12NestedBank (s : Fin 16) :=
  (Fin (r12DonorUnitBank s).size ⊕ Fin (r12DonorSurvivorBank s).size) ⊕
    (Fin (r12ExternalBank s).size ⊕ Fin (r12ReservedBank s).size)

def r12BankToReceipt (s : Fin 16) : R12NestedBank s → Fin 27 :=
  Sum.elim (Sum.elim (fun i => (r12DonorUnitBank s)[i.val])
                    (fun i => (r12DonorSurvivorBank s)[i.val]))
           (Sum.elim (fun i => (r12ExternalBank s)[i.val])
                    (fun i => (r12ReservedBank s)[i.val]))

set_option maxHeartbeats 3000000 in
theorem r12BankBijective (s : Fin 16) : Function.Bijective (r12BankToReceipt s) := by
  unfold Function.Bijective Function.Injective Function.Surjective
  fin_cases s <;> decide +kernel

noncomputable def r12NestedBankEquiv (s : Fin 16) : R12NestedBank s ≃ Fin 27 :=
  Equiv.ofBijective (r12BankToReceipt s) (r12BankBijective s)

/-- A banked rank chart may use this exact order (rather than a new chart).
The direction of the equivalence is bank to physical receipt. -/
def r12BankThird (s : Fin 16) (j : R12NestedBank s) : Fin 593 :=
  r12NestedThird s (r12BankToReceipt s j)

def r12BankMiddle (s : Fin 16) (j : R12NestedBank s) : Option ℕ :=
  r12ReceiptMiddleLiteral s (r12BankToReceipt s j)

#print axioms r12BankBijective
#print axioms r12NestedBankEquiv
end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169

theorem r12_bank_sizes (j : Fin 16) :
    let X := r12EmbeddingData j
    X.units.length = (r12DonorUnitBank j).size ∧
    X.survivors.length = (r12DonorSurvivorBank j).size ∧
    X.outside.length = (r12ExternalBank j).size ∧
    X.reserved.length = (r12ReservedBank j).size := by
  fin_cases j <;> decide +kernel

abbrev R12ActualBank (j : Fin 16) :=
  let X := r12EmbeddingData j
  (Fin X.units.length ⊕ Fin X.survivors.length) ⊕
    (Fin X.outside.length ⊕ Fin X.reserved.length)

def r12ActualBankTransport (j : Fin 16) : R12ActualBank j ≃ R12NestedBank j :=
  let h := r12_bank_sizes j
  Equiv.sumCongr (Equiv.sumCongr (finCongr h.1) (finCongr h.2.1))
    (Equiv.sumCongr (finCongr h.2.2.1) (finCongr h.2.2.2))

noncomputable def r12ActualBankEquiv (j : Fin 16) : R12ActualBank j ≃ Fin 27 :=
  (r12ActualBankTransport j).trans (r12NestedBankEquiv j)

#print axioms r12ActualBankEquiv
end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169

/-- Raw middle readback, distinct from the surviving combination coordinate
whose actual middle is expanded by the donor frame. -/
def r12BankActualMiddle (s : Fin 16) : R12ActualBank s → Option ℕ :=
  let X := r12EmbeddingData s
  Sum.elim
    (Sum.elim (fun i : Fin X.units.length => some (X.base+X.units[i.val]))
              (fun _ : Fin X.survivors.length => none))
    (Sum.elim (fun i : Fin X.outside.length => some X.outside[i.val])
              (fun i : Fin X.reserved.length => some (X.succBase+X.reserved[i.val])))

theorem r12BankBind (s : Fin 16) : ∀ j : R12ActualBank s,
    r12BankActualMiddle s j =
      r12ReceiptMiddleLiteral s (r12BankToReceipt s (r12ActualBankTransport s j)) := by
  fin_cases s <;> decide +kernel

theorem r12BankBind_equiv (s : Fin 16) (j : R12ActualBank s) :
    r12BankActualMiddle s j = r12ReceiptMiddleLiteral s (r12ActualBankEquiv s j) :=
  r12BankBind s j

#print axioms r12BankBind_equiv
end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split172
noncomputable section

abbrev R12FrozenReceiverFrame := Fin 39 ⊕ Fin 27 ≃ Fin 66
abbrev R12FrozenSuccessorFrame (j : Fin 16) :=
  let X := r12EmbeddingData j
  Fin X.s ⊕ Fin (66-X.s) ≃ Fin 66
abbrev R12FrozenDonorFrame (j : Fin 16) :=
  let X := r12EmbeddingData j
  Fin (66-X.s) ⊕ Fin 13 ≃ Fin X.m

def r12NestedLiteral (j : Fin 16) (S : R12FrozenSuccessorFrame j)
    (D : R12FrozenReceiverFrame) (E : R12FrozenDonorFrame j) :
    Matrix (Fin 27) (Fin 27) (MvPolynomial (RawVar 593 66) ℂ) :=
  let X := r12EmbeddingData j
  let h := r12_embedding_ok j
  frozenNestedMatrix (r12FrozenLabels X h) S D E (r12UnitsEmb X h)
    (r12SurvivesEmb X h) X.cutoff (r12ActualBankEquiv j)

theorem r12_nested_literal_local (j : Fin 16) (S : R12FrozenSuccessorFrame j)
    (D : R12FrozenReceiverFrame) (E : R12FrozenDonorFrame j)
    (hSD : ∀ u v, outPart S u≠outPart D v) :
    ∃ p : RawVar 593 66 → ℂ, (r12NestedLiteral j S D E).map (eval p)=1 := by
  let X := r12EmbeddingData j
  let h := r12_embedding_ok j
  obtain ⟨p, hp, _, _⟩ := frozen_nested_vandermonde_local
    (r12FrozenLabels X h) S D E (r12UnitsEmb X h) (r12SurvivesEmb X h) X.cutoff
    (r12ActualBankEquiv j) hSD h.m_eq h.cutoff_lo h.cutoff_hi (r12_units_cutoff X h)
  exact ⟨p,hp⟩

/-- The two successor charts are frozen by width before any evaluation. -/
theorem r12SuccessorSize (j : Fin 16) : (r12EmbeddingData j).s≤66 := by
  fin_cases j <;> decide +kernel

def r12SuccessorAtWidth (D : R12FrozenReceiverFrame) (n : ℕ)
    (hn : n≤66) (hcap : 66-n≤39) : Fin n ⊕ Fin (66-n) ≃ Fin 66 :=
  Classical.choose (choose_fixed_successor_frame (b:=66) (s:=n) (t:=39)
    D (Nat.add_sub_of_le hn) hcap)

def r12FixedS (D : R12FrozenReceiverFrame) (j : Fin 16) : R12FrozenSuccessorFrame j :=
  r12SuccessorAtWidth D (r12EmbeddingData j).s (r12SuccessorSize j) (r12_embedding_ok j).width

theorem r12_fixed_disj (D : R12FrozenReceiverFrame) (j : Fin 16)
    (u : Fin (66-(r12EmbeddingData j).s)) (v : Fin 27) :
    outPart (r12FixedS D j) u≠outPart D v :=
  Classical.choose_spec (choose_fixed_successor_frame (b:=66) (s:=(r12EmbeddingData j).s)
    (t:=39) D (Nat.add_sub_of_le (r12SuccessorSize j)) (r12_embedding_ok j).width) u v

theorem r12_chart_shape (j : Fin 16) :
    let X := r12EmbeddingData j
    if X.base=395 then X.m=39 ∧ X.s=40 else X.m=40 ∧ X.s=39 := by
  fin_cases j <;> decide +kernel

def r12FixedE (E9 : Fin 27 ⊕ Fin 13 ≃ Fin 40) (E10 : Fin 26 ⊕ Fin 13 ≃ Fin 39)
    (j : Fin 16) : R12FrozenDonorFrame j :=
  if h : (r12EmbeddingData j).base=395 then
    let h' := if_pos h ▸ r12_chart_shape j
    (by change Fin (66-(r12EmbeddingData j).s) ⊕ Fin 13 ≃ Fin (r12EmbeddingData j).m; rw [h'.1,h'.2]; exact E10)
  else
    let h' := if_neg h ▸ r12_chart_shape j
    (by change Fin (66-(r12EmbeddingData j).s) ⊕ Fin 13 ≃ Fin (r12EmbeddingData j).m; rw [h'.1,h'.2]; exact E9)

#print axioms r12FixedE
#print axioms r12_fixed_disj

#print axioms r12_nested_literal_local
end
end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split159.Pilot RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split172
noncomputable section

def r12BankRawEval (s : Fin 16) (S : R12FrozenSuccessorFrame s)
    (E : R12FrozenDonorFrame s) (x : Params→ℂ) (j : R12ActualBank s) : Coords 66 :=
  let X := r12EmbeddingData s
  let h := r12_embedding_ok s
  fun k => eval x (nestedRow (r12FrozenLabels X h) S E
    (r12UnitsEmb X h) (r12SurvivesEmb X h) X.cutoff j k)

private theorem r12_receiver_labels (s : Fin 16) :
    (r12FrozenLabels (r12EmbeddingData s) (r12_embedding_ok s)).receiver=lab roster 12 := by
  apply Function.Embedding.ext
  intro i
  exact Fin.ext ((roster_number 12 i).symm)

/-- Rank witness columns are evaluated at the actual shared middle tuple, using
the exact receipt column order, without reusing the local witness coordinates. -/
theorem r12_nested_middle_projected (s : Fin 16) (S : R12FrozenSuccessorFrame s)
    (D : R12FrozenReceiverFrame) (E : R12FrozenDonorFrame s) (x : Params→ℂ) (j : Fin 27) :
    vecMul (r12BankRawEval s S E x ((r12ActualBankEquiv s).symm j))
      (literalHeadQuotient (s:=39) (b:=66) D (labels (midRaw x) (lab roster 12))) =
      ((r12NestedLiteral s S D E).map (eval x)).col j := by
  have h := frozen_nested_column
    (r12FrozenLabels (r12EmbeddingData s) (r12_embedding_ok s)) S D E
    (r12UnitsEmb (r12EmbeddingData s) (r12_embedding_ok s))
    (r12SurvivesEmb (r12EmbeddingData s) (r12_embedding_ok s))
    (r12EmbeddingData s).cutoff (r12ActualBankEquiv s) x j
  dsimp only at h
  rw [r12_receiver_labels] at h
  exact h

#print axioms r12_nested_middle_projected
end
end RectangularH3.SmallWide.Split169
