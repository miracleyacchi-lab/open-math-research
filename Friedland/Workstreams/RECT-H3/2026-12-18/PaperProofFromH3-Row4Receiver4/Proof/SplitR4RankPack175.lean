import Mathlib.Tactic.FinCases
import Mathlib.Logic.Equiv.Fin.Basic
import SplitFrozenNestedVandermonde172
import SplitFullChart165


namespace RectangularH3.SmallWide.Split169

def r4NestedSlots (s : Fin 12) : Fin 39 := (#[4,26,27,28,29,30,31,32,33,34,35,36] : Array (Fin 39))[s.val]!

def r4ReceiptMiddleLiteral (s : Fin 12) : Fin 27 → Option ℕ :=
  fun j => ((#[#[some 24,some 25,some 26,some 27,some 28,some 29,some 83,some 79,some 80,some 81,some 82,some 84,some 85,some 86,some 87,some 88,some 89,some 90,some 91,some 92,some 64,some 59,some 60,some 61,some 62,none,none],#[some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 437,some 438,some 439,some 440,some 441,some 105,none,none,none,none,none,none,none,none,none,none,none,none,none],#[some 442,some 443,some 444,some 445,some 446,some 447,some 448,some 449,some 450,some 451,some 452,some 453,some 454,some 106,some 105,none,none,none,none,none,none,none,none,none,none,none,none],#[some 455,some 456,some 457,some 458,some 459,some 460,some 461,some 462,some 463,some 464,some 465,some 466,some 467,some 107,some 105,some 106,none,none,none,none,none,none,none,none,none,none,none],#[some 468,some 469,some 470,some 471,some 472,some 473,some 474,some 475,some 476,some 477,some 478,some 479,some 480,some 108,some 105,some 106,some 107,none,none,none,none,none,none,none,none,none,none],#[some 481,some 482,some 483,some 484,some 485,some 486,some 487,some 488,some 489,some 490,some 491,some 492,some 493,some 109,some 105,some 106,some 107,some 108,none,none,none,none,none,none,none,none,none],#[some 494,some 495,some 496,some 497,some 498,some 499,some 500,some 501,some 502,some 503,some 504,some 505,some 506,some 110,some 105,some 106,some 107,some 108,some 109,none,none,none,none,none,none,none,none],#[some 507,some 508,some 509,some 510,some 511,some 512,some 513,some 514,some 515,some 516,some 517,some 518,some 117,some 105,some 106,some 107,some 108,some 109,some 110,none,some 48,some 46,some 47,some 49,some 50,some 51,some 52],#[some 519,some 520,some 521,some 522,some 523,some 524,some 525,some 526,some 527,some 528,some 529,some 530,some 111,some 105,some 106,some 107,some 108,some 109,some 110,some 59,none,none,none,none,none,none,none],#[some 531,some 532,some 533,some 534,some 535,some 536,some 537,some 538,some 539,some 540,some 541,some 542,some 112,some 105,some 106,some 107,some 108,some 109,some 110,some 60,some 59,none,none,none,none,none,none],#[some 543,some 544,some 545,some 546,some 547,some 548,some 549,some 550,some 551,some 552,some 553,some 554,some 113,some 105,some 106,some 107,some 108,some 109,some 110,some 61,some 59,some 60,none,none,none,none,none],#[some 555,some 556,some 557,some 558,some 559,some 560,some 561,some 562,some 563,some 564,some 565,some 566,some 114,some 105,some 106,some 107,some 108,some 109,some 110,some 62,some 59,some 60,some 61,none,none,none,none]] : Array (Array (Option ℕ)))[s.val]!)[j.val]!

def r4NestedThird (s : Fin 12) : Fin 27 → Fin 593 :=
  fun j => ((#[#[24,25,26,27,28,29,83,83,83,83,83,83,83,83,83,83,83,83,83,83,64,64,64,64,64,64,64],#[429,430,431,432,433,434,435,436,437,438,439,440,441,105,105,105,105,105,105,105,105,105,105,105,105,105,105],#[442,443,444,445,446,447,448,449,450,451,452,453,454,106,106,106,106,106,106,106,106,106,106,106,106,106,106],#[455,456,457,458,459,460,461,462,463,464,465,466,467,107,107,107,107,107,107,107,107,107,107,107,107,107,107],#[468,469,470,471,472,473,474,475,476,477,478,479,480,108,108,108,108,108,108,108,108,108,108,108,108,108,108],#[481,482,483,484,485,486,487,488,489,490,491,492,493,109,109,109,109,109,109,109,109,109,109,109,109,109,109],#[494,495,496,497,498,499,500,501,502,503,504,505,506,110,110,110,110,110,110,110,110,110,110,110,110,110,110],#[507,508,509,510,511,512,513,514,515,516,517,518,117,117,117,117,117,117,117,117,48,48,48,48,48,48,48],#[519,520,521,522,523,524,525,526,527,528,529,530,111,111,111,111,111,111,111,59,59,59,59,59,59,59,59],#[531,532,533,534,535,536,537,538,539,540,541,542,112,112,112,112,112,112,112,60,60,60,60,60,60,60,60],#[543,544,545,546,547,548,549,550,551,552,553,554,113,113,113,113,113,113,113,61,61,61,61,61,61,61,61],#[555,556,557,558,559,560,561,562,563,564,565,566,114,114,114,114,114,114,114,62,62,62,62,62,62,62,62]] : Array (Array (Fin 593)))[s.val]!)[j.val]!

end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169

structure R4EmbeddingData where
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

def r4EmbeddingData : Fin 12 → R4EmbeddingData
  | 0 => ⟨40,39,39,79,14,[20,21,22,23,25],[11,12],[24,25,26,27,28,29],[4,0,1,2,3,5,6,7,8,9,10,11,12,13]⟩
  | 1 => ⟨39,40,79,118,26,[26],[0,1,2,3,4,5,6,7,8,9,10,11,12],[429,430,431,432,433,434,435,436,437,438,439,440,441],[]⟩
  | 2 => ⟨39,40,79,118,26,[26,27],[1,2,3,4,5,6,7,8,9,10,11,12],[442,443,444,445,446,447,448,449,450,451,452,453,454],[]⟩
  | 3 => ⟨39,40,79,118,26,[26,27,28],[2,3,4,5,6,7,8,9,10,11,12],[455,456,457,458,459,460,461,462,463,464,465,466,467],[]⟩
  | 4 => ⟨39,40,79,118,26,[26,27,28,29],[3,4,5,6,7,8,9,10,11,12],[468,469,470,471,472,473,474,475,476,477,478,479,480],[]⟩
  | 5 => ⟨39,40,79,118,26,[26,27,28,29,30],[4,5,6,7,8,9,10,11,12],[481,482,483,484,485,486,487,488,489,490,491,492,493],[]⟩
  | 6 => ⟨39,40,79,118,26,[26,27,28,29,30,31],[5,6,7,8,9,10,11,12],[494,495,496,497,498,499,500,501,502,503,504,505,506],[]⟩
  | 7 => ⟨39,40,79,118,26,[26,27,28,29,30,31,38],[12],[507,508,509,510,511,512,513,514,515,516,517,518,48,46,47,49,50,51,52],[]⟩
  | 8 => ⟨40,39,39,79,14,[20],[6,7,8,9,10,11,12],[519,520,521,522,523,524,525,526,527,528,529,530],[32,26,27,28,29,30,31]⟩
  | 9 => ⟨40,39,39,79,14,[20,21],[7,8,9,10,11,12],[531,532,533,534,535,536,537,538,539,540,541,542],[33,26,27,28,29,30,31]⟩
  | 10 => ⟨40,39,39,79,14,[20,21,22],[8,9,10,11,12],[543,544,545,546,547,548,549,550,551,552,553,554],[34,26,27,28,29,30,31]⟩
  | 11 => ⟨40,39,39,79,14,[20,21,22,23],[9,10,11,12],[555,556,557,558,559,560,561,562,563,564,565,566],[35,26,27,28,29,30,31]⟩
  | _ => default


/-- Ledger constraints checked once per actual seat, not pairwise across the large label set. -/
structure R4EmbeddingOK (X : R4EmbeddingData) : Prop where
  m_eq : (66-X.s)+13=X.m
  width : 66-X.s ≤ 39
  cutoff_lo : 13 ≤ X.cutoff
  cutoff_hi : X.cutoff ≤ X.m
  bank_sum : (X.units.length+X.survivors.length)+(X.outside.length+X.reserved.length)=27
  phys_bounds : X.base+X.m ≤ 593 ∧ X.succBase+X.s ≤ 593
  intervals :
    (X.base+X.m ≤ X.succBase ∨ X.succBase+X.s ≤ X.base) ∧
    (X.base+X.m ≤ 158 ∨ 197 ≤ X.base) ∧
    (X.succBase+X.s ≤ 158 ∨ 197 ≤ X.succBase)
  units_nd : X.units.Nodup
  survives_nd : X.survivors.Nodup
  outside_nd : X.outside.Nodup
  reserved_nd : X.reserved.Nodup
  units_ok : X.units.all (fun j => (X.cutoff≤j) && (j<X.m))=true
  survives_ok : X.survivors.all (fun j => j<13)=true
  outside_ok : X.outside.all (fun j => (j<593) &&
    ((j<X.base)||(X.base+X.m≤j)) &&
    ((j<X.succBase)||(X.succBase+X.s≤j)) &&
    ((j<158)||(197≤j)))=true
  reserved_ok : X.reserved.all (fun j => j<X.s)=true

set_option maxHeartbeats 3000000 in
theorem r4_embedding_ok (j : Fin 12) : R4EmbeddingOK (r4EmbeddingData j) := by
  fin_cases j <;> constructor <;> decide +kernel

private theorem get_mem_exact4 (L : List ℕ) (j : Fin L.length) : L[j.val] ∈ L :=
  List.getElem_mem j.isLt

def embedList4 (L : List ℕ) (n : ℕ) (hnd : L.Nodup)
    (h : ∀ j ∈ L, j<n) : Fin L.length ↪ Fin n where
  toFun j := ⟨L[j.val],h _ (get_mem_exact4 L j)⟩
  inj' := fun i j he => Fin.ext ((List.getElem_inj hnd).mp (congrArg Fin.val he))

theorem get_units_bounds4 (X : R4EmbeddingData) (h : R4EmbeddingOK X)
    (j : ℕ) (hj : j∈X.units) : X.cutoff≤j ∧ j<X.m := by
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using List.all_eq_true.mp h.units_ok j hj

theorem get_outside_bounds4 (X : R4EmbeddingData) (h : R4EmbeddingOK X)
    (j : ℕ) (hj : j∈X.outside) :
    ((j<593 ∧ (j<X.base ∨ X.base+X.m≤j)) ∧
      (j<X.succBase ∨ X.succBase+X.s≤j)) ∧
      (j<158 ∨ 197≤j) := by
  simpa only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] using List.all_eq_true.mp h.outside_ok j hj

def r4UnitsEmb (X : R4EmbeddingData) (h : R4EmbeddingOK X) : Fin X.units.length ↪ Fin X.m :=
  embedList4 X.units X.m h.units_nd fun j hj => (get_units_bounds4 X h j hj).2

theorem r4_units_cutoff (X : R4EmbeddingData) (h : R4EmbeddingOK X) (j : Fin X.units.length) :
    X.cutoff≤(r4UnitsEmb X h j).val :=
  (get_units_bounds4 X h _ (get_mem_exact4 X.units j)).1

def r4SurvivesEmb (X : R4EmbeddingData) (h : R4EmbeddingOK X) :
    Fin X.survivors.length ↪ Fin 13 :=
  embedList4 X.survivors 13 h.survives_nd fun j hj => by
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp h.survives_ok j hj

def r4ReservedEmb (X : R4EmbeddingData) (h : R4EmbeddingOK X) :
    Fin X.reserved.length ↪ Fin X.s :=
  embedList4 X.reserved X.s h.reserved_nd fun j hj => by
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp h.reserved_ok j hj

def r4OutsideEmb (X : R4EmbeddingData) (h : R4EmbeddingOK X) :
    Fin X.outside.length ↪ Fin 593 :=
  embedList4 X.outside 593 h.outside_nd fun j hj => (get_outside_bounds4 X h j hj).1.1.1

#print axioms r4_embedding_ok
#print axioms r4UnitsEmb
end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169

private def offset593 {n : ℕ} (a : ℕ) (h : a+n≤593) : Fin n ↪ Fin 593 where
  toFun j := ⟨a+j.val, by have := j.isLt; omega⟩
  inj' := by
    intro i j e
    exact Fin.ext (by have e' := congrArg Fin.val e; change a+i.val=a+j.val at e'; omega)

private theorem offset593_val {n : ℕ} (a : ℕ) (h : a+n≤593) (j : Fin n) :
    (offset593 a h j).val=a+j.val := rfl

theorem r4OutsideMembership (X : R4EmbeddingData) (h : R4EmbeddingOK X) (j : Fin X.outside.length) :
    (r4OutsideEmb X h j).val∈X.outside := List.getElem_mem j.isLt

def r4FrozenLabels (X : R4EmbeddingData) (h : R4EmbeddingOK X) :
    RectangularH3.SmallWide.Split172.Labels 593 X.m X.s 39 X.outside.length X.reserved.length where
  donor := offset593 X.base h.phys_bounds.1
  successor := offset593 X.succBase h.phys_bounds.2
  receiver := offset593 158 (by decide)
  ordinary := r4OutsideEmb X h
  reserved := r4ReservedEmb X h
  distinct := by
    rintro (i|(i|(i|i))) (j|(j|(j|j))) e
    all_goals simp only [Sum.elim_inl,Sum.elim_inr] at e
    all_goals have z := congrArg Fin.val e
    all_goals try simp only [offset593_val] at z
    all_goals have hi := i.isLt; have hj := j.isLt
    all_goals obtain ⟨a,b,c⟩ := h.intervals
    all_goals try have oi := get_outside_bounds4 X h _ (r4OutsideMembership X h i)
    all_goals try have oj := get_outside_bounds4 X h _ (r4OutsideMembership X h j)
    all_goals try simp only [Sum.inl.injEq,Sum.inr.injEq]
    all_goals
      first
      | exact Fin.ext (by omega)
      | exact (r4OutsideEmb X h).injective e
      | exfalso; omega

#print axioms r4FrozenLabels
end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169

def r4DonorUnitBank (s : Fin 12) : Array (Fin 27) :=
  (#[#[21,22,23,24,20],#[13],#[14,13],#[14,15,13],#[14,15,16,13],#[14,15,16,17,13],#[14,15,16,17,18,13],#[13,14,15,16,17,18,12],#[19],#[20,19],#[20,21,19],#[20,21,22,19]] : Array (Array (Fin 27)))[s.val]!

def r4DonorSurvivorBank (s : Fin 12) : Array (Fin 27) :=
  (#[#[25,26],#[14,15,16,17,18,19,20,21,22,23,24,25,26],#[15,16,17,18,19,20,21,22,23,24,25,26],#[16,17,18,19,20,21,22,23,24,25,26],#[17,18,19,20,21,22,23,24,25,26],#[18,19,20,21,22,23,24,25,26],#[19,20,21,22,23,24,25,26],#[19],#[20,21,22,23,24,25,26],#[21,22,23,24,25,26],#[22,23,24,25,26],#[23,24,25,26]] : Array (Array (Fin 27)))[s.val]!

def r4ExternalBank (s : Fin 12) : Array (Fin 27) :=
  (#[#[0,1,2,3,4,5],#[0,1,2,3,4,5,6,7,8,9,10,11,12],#[0,1,2,3,4,5,6,7,8,9,10,11,12],#[0,1,2,3,4,5,6,7,8,9,10,11,12],#[0,1,2,3,4,5,6,7,8,9,10,11,12],#[0,1,2,3,4,5,6,7,8,9,10,11,12],#[0,1,2,3,4,5,6,7,8,9,10,11,12],#[0,1,2,3,4,5,6,7,8,9,10,11,20,21,22,23,24,25,26],#[0,1,2,3,4,5,6,7,8,9,10,11],#[0,1,2,3,4,5,6,7,8,9,10,11],#[0,1,2,3,4,5,6,7,8,9,10,11],#[0,1,2,3,4,5,6,7,8,9,10,11]] : Array (Array (Fin 27)))[s.val]!

def r4ReservedBank (s : Fin 12) : Array (Fin 27) :=
  (#[#[6,7,8,9,10,11,12,13,14,15,16,17,18,19],#[],#[],#[],#[],#[],#[],#[],#[12,13,14,15,16,17,18],#[12,13,14,15,16,17,18],#[12,13,14,15,16,17,18],#[12,13,14,15,16,17,18]] : Array (Array (Fin 27)))[s.val]!


abbrev R4NestedBank (s : Fin 12) :=
  (Fin (r4DonorUnitBank s).size ⊕ Fin (r4DonorSurvivorBank s).size) ⊕
    (Fin (r4ExternalBank s).size ⊕ Fin (r4ReservedBank s).size)

def r4BankToReceipt (s : Fin 12) : R4NestedBank s → Fin 27 :=
  Sum.elim (Sum.elim (fun i => (r4DonorUnitBank s)[i.val])
                    (fun i => (r4DonorSurvivorBank s)[i.val]))
           (Sum.elim (fun i => (r4ExternalBank s)[i.val])
                    (fun i => (r4ReservedBank s)[i.val]))

set_option maxHeartbeats 3000000 in
theorem r4BankBijective (s : Fin 12) : Function.Bijective (r4BankToReceipt s) := by
  unfold Function.Bijective Function.Injective Function.Surjective
  fin_cases s <;> decide +kernel

noncomputable def r4NestedBankEquiv (s : Fin 12) : R4NestedBank s ≃ Fin 27 :=
  Equiv.ofBijective (r4BankToReceipt s) (r4BankBijective s)

/-- A banked rank chart may use this exact order (rather than a new chart).
The direction of the equivalence is bank to physical receipt. -/
def r4BankThird (s : Fin 12) (j : R4NestedBank s) : Fin 593 :=
  r4NestedThird s (r4BankToReceipt s j)

def r4BankMiddle (s : Fin 12) (j : R4NestedBank s) : Option ℕ :=
  r4ReceiptMiddleLiteral s (r4BankToReceipt s j)

#print axioms r4BankBijective
#print axioms r4NestedBankEquiv
end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169

theorem r4_bank_sizes (j : Fin 12) :
    let X := r4EmbeddingData j
    X.units.length = (r4DonorUnitBank j).size ∧
    X.survivors.length = (r4DonorSurvivorBank j).size ∧
    X.outside.length = (r4ExternalBank j).size ∧
    X.reserved.length = (r4ReservedBank j).size := by
  fin_cases j <;> decide +kernel

abbrev R4ActualBank (j : Fin 12) :=
  let X := r4EmbeddingData j
  (Fin X.units.length ⊕ Fin X.survivors.length) ⊕
    (Fin X.outside.length ⊕ Fin X.reserved.length)

def r4ActualBankTransport (j : Fin 12) : R4ActualBank j ≃ R4NestedBank j :=
  let h := r4_bank_sizes j
  Equiv.sumCongr (Equiv.sumCongr (finCongr h.1) (finCongr h.2.1))
    (Equiv.sumCongr (finCongr h.2.2.1) (finCongr h.2.2.2))

noncomputable def r4ActualBankEquiv (j : Fin 12) : R4ActualBank j ≃ Fin 27 :=
  (r4ActualBankTransport j).trans (r4NestedBankEquiv j)

#print axioms r4ActualBankEquiv
end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169

/-- Raw middle readback, distinct from the surviving combination coordinate
whose actual middle is expanded by the donor frame. -/
def r4BankActualMiddle (s : Fin 12) : R4ActualBank s → Option ℕ :=
  let X := r4EmbeddingData s
  Sum.elim
    (Sum.elim (fun i : Fin X.units.length => some (X.base+X.units[i.val]))
              (fun _ : Fin X.survivors.length => none))
    (Sum.elim (fun i : Fin X.outside.length => some X.outside[i.val])
              (fun i : Fin X.reserved.length => some (X.succBase+X.reserved[i.val])))

theorem r4BankBind (s : Fin 12) : ∀ j : R4ActualBank s,
    r4BankActualMiddle s j =
      r4ReceiptMiddleLiteral s (r4BankToReceipt s (r4ActualBankTransport s j)) := by
  fin_cases s <;> decide +kernel

theorem r4BankBind_equiv (s : Fin 12) (j : R4ActualBank s) :
    r4BankActualMiddle s j = r4ReceiptMiddleLiteral s (r4ActualBankEquiv s j) :=
  r4BankBind s j

#print axioms r4BankBind_equiv
end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split172
noncomputable section

abbrev R4FrozenReceiverFrame := Fin 39 ⊕ Fin 27 ≃ Fin 66
abbrev R4FrozenSuccessorFrame (j : Fin 12) :=
  let X := r4EmbeddingData j
  Fin X.s ⊕ Fin (66-X.s) ≃ Fin 66
abbrev R4FrozenDonorFrame (j : Fin 12) :=
  let X := r4EmbeddingData j
  Fin (66-X.s) ⊕ Fin 13 ≃ Fin X.m

def r4NestedLiteral (j : Fin 12) (S : R4FrozenSuccessorFrame j)
    (D : R4FrozenReceiverFrame) (E : R4FrozenDonorFrame j) :
    Matrix (Fin 27) (Fin 27) (MvPolynomial (RawVar 593 66) ℂ) :=
  let X := r4EmbeddingData j
  let h := r4_embedding_ok j
  frozenNestedMatrix (r4FrozenLabels X h) S D E (r4UnitsEmb X h)
    (r4SurvivesEmb X h) X.cutoff (r4ActualBankEquiv j)

theorem r4_nested_literal_local (j : Fin 12) (S : R4FrozenSuccessorFrame j)
    (D : R4FrozenReceiverFrame) (E : R4FrozenDonorFrame j)
    (hSD : ∀ u v, outPart S u≠outPart D v) :
    ∃ p : RawVar 593 66 → ℂ, (r4NestedLiteral j S D E).map (eval p)=1 := by
  let X := r4EmbeddingData j
  let h := r4_embedding_ok j
  obtain ⟨p, hp, _, _⟩ := frozen_nested_vandermonde_local
    (r4FrozenLabels X h) S D E (r4UnitsEmb X h) (r4SurvivesEmb X h) X.cutoff
    (r4ActualBankEquiv j) hSD h.m_eq h.cutoff_lo h.cutoff_hi (r4_units_cutoff X h)
  exact ⟨p,hp⟩

/-- The two successor charts are frozen by width before any evaluation. -/
theorem r4SuccessorSize (j : Fin 12) : (r4EmbeddingData j).s≤66 := by
  fin_cases j <;> decide +kernel

def r4SuccessorAtWidth (D : R4FrozenReceiverFrame) (n : ℕ)
    (hn : n≤66) (hcap : 66-n≤39) : Fin n ⊕ Fin (66-n) ≃ Fin 66 :=
  Classical.choose (choose_fixed_successor_frame (b:=66) (s:=n) (t:=39)
    D (Nat.add_sub_of_le hn) hcap)

def r4FixedS (D : R4FrozenReceiverFrame) (j : Fin 12) : R4FrozenSuccessorFrame j :=
  r4SuccessorAtWidth D (r4EmbeddingData j).s (r4SuccessorSize j) (r4_embedding_ok j).width

theorem r4_fixed_disj (D : R4FrozenReceiverFrame) (j : Fin 12)
    (u : Fin (66-(r4EmbeddingData j).s)) (v : Fin 27) :
    outPart (r4FixedS D j) u≠outPart D v :=
  Classical.choose_spec (choose_fixed_successor_frame (b:=66) (s:=(r4EmbeddingData j).s)
    (t:=39) D (Nat.add_sub_of_le (r4SuccessorSize j)) (r4_embedding_ok j).width) u v

theorem r4_chart_shape (j : Fin 12) :
    let X := r4EmbeddingData j
    if X.base=79 then X.m=39 ∧ X.s=40 else X.m=40 ∧ X.s=39 := by
  fin_cases j <;> decide +kernel

def r4FixedE (E1 : Fin 27 ⊕ Fin 13 ≃ Fin 40) (E2 : Fin 26 ⊕ Fin 13 ≃ Fin 39)
    (j : Fin 12) : R4FrozenDonorFrame j :=
  if h : (r4EmbeddingData j).base=79 then
    let h' := if_pos h ▸ r4_chart_shape j
    (by change Fin (66-(r4EmbeddingData j).s) ⊕ Fin 13 ≃ Fin (r4EmbeddingData j).m; rw [h'.1,h'.2]; exact E2)
  else
    let h' := if_neg h ▸ r4_chart_shape j
    (by change Fin (66-(r4EmbeddingData j).s) ⊕ Fin 13 ≃ Fin (r4EmbeddingData j).m; rw [h'.1,h'.2]; exact E1)

#print axioms r4FixedE
#print axioms r4_fixed_disj

#print axioms r4_nested_literal_local
end
end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split159.Pilot RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split172
noncomputable section

def r4BankRawEval (s : Fin 12) (S : R4FrozenSuccessorFrame s)
    (E : R4FrozenDonorFrame s) (x : Params→ℂ) (j : R4ActualBank s) : Coords 66 :=
  let X := r4EmbeddingData s
  let h := r4_embedding_ok s
  fun k => eval x (nestedRow (r4FrozenLabels X h) S E
    (r4UnitsEmb X h) (r4SurvivesEmb X h) X.cutoff j k)

private theorem r4_receiver_labels (s : Fin 12) :
    (r4FrozenLabels (r4EmbeddingData s) (r4_embedding_ok s)).receiver=lab roster 4 := by
  apply Function.Embedding.ext
  intro i
  exact Fin.ext ((roster_number 4 i).symm)

/-- Rank witness columns are evaluated at the actual shared middle tuple, using
the exact receipt column order, without reusing the local witness coordinates. -/
theorem r4_nested_middle_projected (s : Fin 12) (S : R4FrozenSuccessorFrame s)
    (D : R4FrozenReceiverFrame) (E : R4FrozenDonorFrame s) (x : Params→ℂ) (j : Fin 27) :
    vecMul (r4BankRawEval s S E x ((r4ActualBankEquiv s).symm j))
      (literalHeadQuotient (s:=39) (b:=66) D (labels (midRaw x) (lab roster 4))) =
      ((r4NestedLiteral s S D E).map (eval x)).col j := by
  have h := frozen_nested_column
    (r4FrozenLabels (r4EmbeddingData s) (r4_embedding_ok s)) S D E
    (r4UnitsEmb (r4EmbeddingData s) (r4_embedding_ok s))
    (r4SurvivesEmb (r4EmbeddingData s) (r4_embedding_ok s))
    (r4EmbeddingData s).cutoff (r4ActualBankEquiv s) x j
  dsimp only at h
  rw [r4_receiver_labels] at h
  exact h

#print axioms r4_nested_middle_projected
end
end RectangularH3.SmallWide.Split169
