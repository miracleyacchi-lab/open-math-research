import Mathlib.Tactic.FinCases
import Mathlib.Logic.Equiv.Fin.Basic
import SplitFrozenNestedVandermonde172
import SplitFullChart165


namespace RectangularH3.SmallWide.Split169

def r7NestedSlots (s : Fin 14) : Fin 39 := (#[8,9,10,11,12,13,14,15,26,27,28,29,30,31] : Array (Fin 39))[s.val]!

def r7ReceiptMiddleLiteral (s : Fin 14) : Fin 26 → Option ℕ :=
  fun j => ((#[#[some 88,some 89,some 90,some 91,some 92,some 93,some 94,some 95,some 96,some 97,some 98,some 211,none,none,none,none,none,none,none,none,none,none,none,none,none,some 184],#[some 99,some 100,some 101,some 102,some 103,some 104,some 105,some 106,some 107,some 108,some 109,some 212,some 211,none,none,none,none,none,none,none,none,none,none,none,none,some 185],#[some 110,some 111,some 112,some 113,some 114,some 115,some 116,some 117,some 118,some 119,some 120,some 213,some 211,some 212,none,none,none,none,none,none,none,none,none,none,none,some 186],#[some 121,some 122,some 123,some 124,some 125,some 126,some 127,some 128,some 129,some 130,some 131,some 214,some 211,some 212,some 213,none,none,none,none,none,none,none,none,none,none,some 187],#[some 132,some 133,some 134,some 135,some 136,some 137,some 138,some 139,some 140,some 141,some 142,some 215,some 211,some 212,some 213,some 214,none,none,none,none,none,none,none,none,none,some 188],#[some 143,some 144,some 145,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 153,some 216,some 211,some 212,some 213,some 214,some 215,none,none,none,none,none,none,none,none,some 189],#[some 154,some 155,some 156,some 157,some 316,some 317,some 318,some 319,some 320,some 321,some 322,some 217,some 211,some 212,some 213,some 214,some 215,some 216,none,none,none,none,none,none,none,some 190],#[some 323,some 324,some 325,some 326,some 327,some 328,some 329,some 330,some 331,some 332,some 333,some 334,some 335,some 336,some 221,some 211,some 212,some 213,some 214,some 215,some 216,some 217,none,none,none,some 175],#[some 486,some 487,some 488,some 489,some 490,some 191,none,none,none,none,none,none,some 230,some 223,some 224,some 225,some 226,some 227,some 228,some 229,some 231,some 232,some 233,some 234,some 235,some 236],#[some 491,some 492,some 493,some 494,some 495,some 192,some 191,none,none,none,none,none,some 231,some 223,some 224,some 225,some 226,some 227,some 228,some 229,some 230,some 232,some 233,some 234,some 235,some 236],#[some 496,some 497,some 498,some 499,some 500,some 193,some 191,some 192,none,none,none,none,some 232,some 223,some 224,some 225,some 226,some 227,some 228,some 229,some 230,some 231,some 233,some 234,some 235,some 236],#[some 501,some 502,some 503,some 504,some 505,some 194,some 191,some 192,some 193,none,none,none,some 233,some 223,some 224,some 225,some 226,some 227,some 228,some 229,some 230,some 231,some 232,some 234,some 235,some 236],#[some 506,some 507,some 508,some 509,some 510,some 195,some 191,some 192,some 193,some 194,none,none,some 234,some 223,some 224,some 225,some 226,some 227,some 228,some 229,some 230,some 231,some 232,some 233,some 235,some 236],#[some 511,some 512,some 513,some 514,some 515,some 196,some 191,some 192,some 193,some 194,some 195,none,some 235,some 223,some 224,some 225,some 226,some 227,some 228,some 229,some 230,some 231,some 232,some 233,some 234,some 236]] : Array (Array (Option ℕ)))[s.val]!)[j.val]!

def r7NestedThird (s : Fin 14) : Fin 26 → Fin 593 :=
  fun j => ((#[#[88,89,90,91,92,93,94,95,96,97,98,211,211,211,211,211,211,211,211,211,211,211,211,211,211,184],#[99,100,101,102,103,104,105,106,107,108,109,212,212,212,212,212,212,212,212,212,212,212,212,212,212,185],#[110,111,112,113,114,115,116,117,118,119,120,213,213,213,213,213,213,213,213,213,213,213,213,213,213,186],#[121,122,123,124,125,126,127,128,129,130,131,214,214,214,214,214,214,214,214,214,214,214,214,214,214,187],#[132,133,134,135,136,137,138,139,140,141,142,215,215,215,215,215,215,215,215,215,215,215,215,215,215,188],#[143,144,145,146,147,148,149,150,151,152,153,216,216,216,216,216,216,216,216,216,216,216,216,216,216,189],#[154,155,156,157,316,317,318,319,320,321,322,217,217,217,217,217,217,217,217,217,217,217,217,217,217,190],#[323,324,325,326,327,328,329,330,331,332,333,334,335,336,221,221,221,221,221,221,221,221,221,221,221,175],#[486,487,488,489,490,191,191,191,191,191,191,191,230,230,230,230,230,230,230,230,230,230,230,230,230,230],#[491,492,493,494,495,192,192,192,192,192,192,192,231,231,231,231,231,231,231,231,231,231,231,231,231,231],#[496,497,498,499,500,193,193,193,193,193,193,193,232,232,232,232,232,232,232,232,232,232,232,232,232,232],#[501,502,503,504,505,194,194,194,194,194,194,194,233,233,233,233,233,233,233,233,233,233,233,233,233,233],#[506,507,508,509,510,195,195,195,195,195,195,195,234,234,234,234,234,234,234,234,234,234,234,234,234,234],#[511,512,513,514,515,196,196,196,196,196,196,196,235,235,235,235,235,235,235,235,235,235,235,235,235,235]] : Array (Array (Fin 593)))[s.val]!)[j.val]!

end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169

structure R7EmbeddingData where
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

def r7EmbeddingData : Fin 14 → R7EmbeddingData
  | 0 => ⟨40,39,197,237,14,[14],[0,1,2,3,4,5,6,7,8,9,10,11,12],[88,89,90,91,92,93,94,95,96,97,98,184],[]⟩
  | 1 => ⟨40,39,197,237,14,[14,15],[1,2,3,4,5,6,7,8,9,10,11,12],[99,100,101,102,103,104,105,106,107,108,109,185],[]⟩
  | 2 => ⟨40,39,197,237,14,[14,15,16],[2,3,4,5,6,7,8,9,10,11,12],[110,111,112,113,114,115,116,117,118,119,120,186],[]⟩
  | 3 => ⟨40,39,197,237,14,[14,15,16,17],[3,4,5,6,7,8,9,10,11,12],[121,122,123,124,125,126,127,128,129,130,131,187],[]⟩
  | 4 => ⟨40,39,197,237,14,[14,15,16,17,18],[4,5,6,7,8,9,10,11,12],[132,133,134,135,136,137,138,139,140,141,142,188],[]⟩
  | 5 => ⟨40,39,197,237,14,[14,15,16,17,18,19],[5,6,7,8,9,10,11,12],[143,144,145,146,147,148,149,150,151,152,153,189],[]⟩
  | 6 => ⟨40,39,197,237,14,[14,15,16,17,18,19,20],[6,7,8,9,10,11,12],[154,155,156,157,316,317,318,319,320,321,322,190],[]⟩
  | 7 => ⟨40,39,197,237,14,[14,15,16,17,18,19,20,24],[10,11,12],[323,324,325,326,327,328,329,330,331,332,333,334,335,336,175],[]⟩
  | 8 => ⟨39,40,158,197,26,[33],[7,8,9,10,11,12],[486,487,488,489,490],[33,26,27,28,29,30,31,32,34,35,36,37,38,39]⟩
  | 9 => ⟨39,40,158,197,26,[33,34],[8,9,10,11,12],[491,492,493,494,495],[34,26,27,28,29,30,31,32,33,35,36,37,38,39]⟩
  | 10 => ⟨39,40,158,197,26,[33,34,35],[9,10,11,12],[496,497,498,499,500],[35,26,27,28,29,30,31,32,33,34,36,37,38,39]⟩
  | 11 => ⟨39,40,158,197,26,[33,34,35,36],[10,11,12],[501,502,503,504,505],[36,26,27,28,29,30,31,32,33,34,35,37,38,39]⟩
  | 12 => ⟨39,40,158,197,26,[33,34,35,36,37],[11,12],[506,507,508,509,510],[37,26,27,28,29,30,31,32,33,34,35,36,38,39]⟩
  | 13 => ⟨39,40,158,197,26,[33,34,35,36,37,38],[12],[511,512,513,514,515],[38,26,27,28,29,30,31,32,33,34,35,36,37,39]⟩
  | _ => default


/-- Ledger constraints checked once per actual seat, not pairwise across the large label set. -/
structure R7EmbeddingOK (X : R7EmbeddingData) : Prop where
  m_eq : (66-X.s)+13=X.m
  width : 66-X.s ≤ 40
  cutoff_lo : 13 ≤ X.cutoff
  cutoff_hi : X.cutoff ≤ X.m
  bank_sum : (X.units.length+X.survivors.length)+(X.outside.length+X.reserved.length)=26
  phys_bounds : X.base+X.m ≤ 593 ∧ X.succBase+X.s ≤ 593
  intervals :
    (X.base+X.m ≤ X.succBase ∨ X.succBase+X.s ≤ X.base) ∧
    (X.base+X.m ≤ 276 ∨ 316 ≤ X.base) ∧
    (X.succBase+X.s ≤ 276 ∨ 316 ≤ X.succBase)
  units_nd : X.units.Nodup
  survives_nd : X.survivors.Nodup
  outside_nd : X.outside.Nodup
  reserved_nd : X.reserved.Nodup
  units_ok : X.units.all (fun j => (X.cutoff≤j) && (j<X.m))=true
  survives_ok : X.survivors.all (fun j => j<13)=true
  outside_ok : X.outside.all (fun j => (j<593) &&
    ((j<X.base)||(X.base+X.m≤j)) &&
    ((j<X.succBase)||(X.succBase+X.s≤j)) &&
    ((j<276)||(316≤j)))=true
  reserved_ok : X.reserved.all (fun j => j<X.s)=true

set_option maxHeartbeats 3000000 in
theorem r7_embedding_ok (j : Fin 14) : R7EmbeddingOK (r7EmbeddingData j) := by
  fin_cases j <;> constructor <;> decide +kernel

private theorem get_mem_exact7 (L : List ℕ) (j : Fin L.length) : L[j.val] ∈ L :=
  List.getElem_mem j.isLt

def embedList7 (L : List ℕ) (n : ℕ) (hnd : L.Nodup)
    (h : ∀ j ∈ L, j<n) : Fin L.length ↪ Fin n where
  toFun j := ⟨L[j.val],h _ (get_mem_exact7 L j)⟩
  inj' := fun i j he => Fin.ext ((List.getElem_inj hnd).mp (congrArg Fin.val he))

theorem get_units_bounds7 (X : R7EmbeddingData) (h : R7EmbeddingOK X)
    (j : ℕ) (hj : j∈X.units) : X.cutoff≤j ∧ j<X.m := by
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using List.all_eq_true.mp h.units_ok j hj

theorem get_outside_bounds7 (X : R7EmbeddingData) (h : R7EmbeddingOK X)
    (j : ℕ) (hj : j∈X.outside) :
    ((j<593 ∧ (j<X.base ∨ X.base+X.m≤j)) ∧
      (j<X.succBase ∨ X.succBase+X.s≤j)) ∧
      (j<276 ∨ 316≤j) := by
  simpa only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] using List.all_eq_true.mp h.outside_ok j hj

def r7UnitsEmb (X : R7EmbeddingData) (h : R7EmbeddingOK X) : Fin X.units.length ↪ Fin X.m :=
  embedList7 X.units X.m h.units_nd fun j hj => (get_units_bounds7 X h j hj).2

theorem r7_units_cutoff (X : R7EmbeddingData) (h : R7EmbeddingOK X) (j : Fin X.units.length) :
    X.cutoff≤(r7UnitsEmb X h j).val :=
  (get_units_bounds7 X h _ (get_mem_exact7 X.units j)).1

def r7SurvivesEmb (X : R7EmbeddingData) (h : R7EmbeddingOK X) :
    Fin X.survivors.length ↪ Fin 13 :=
  embedList7 X.survivors 13 h.survives_nd fun j hj => by
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp h.survives_ok j hj

def r7ReservedEmb (X : R7EmbeddingData) (h : R7EmbeddingOK X) :
    Fin X.reserved.length ↪ Fin X.s :=
  embedList7 X.reserved X.s h.reserved_nd fun j hj => by
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp h.reserved_ok j hj

def r7OutsideEmb (X : R7EmbeddingData) (h : R7EmbeddingOK X) :
    Fin X.outside.length ↪ Fin 593 :=
  embedList7 X.outside 593 h.outside_nd fun j hj => (get_outside_bounds7 X h j hj).1.1.1

#print axioms r7_embedding_ok
#print axioms r7UnitsEmb
end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169

private def offset593 {n : ℕ} (a : ℕ) (h : a+n≤593) : Fin n ↪ Fin 593 where
  toFun j := ⟨a+j.val, by have := j.isLt; omega⟩
  inj' := by
    intro i j e
    exact Fin.ext (by have e' := congrArg Fin.val e; change a+i.val=a+j.val at e'; omega)

private theorem offset593_val {n : ℕ} (a : ℕ) (h : a+n≤593) (j : Fin n) :
    (offset593 a h j).val=a+j.val := rfl

theorem r7OutsideMembership (X : R7EmbeddingData) (h : R7EmbeddingOK X) (j : Fin X.outside.length) :
    (r7OutsideEmb X h j).val∈X.outside := List.getElem_mem j.isLt

def r7FrozenLabels (X : R7EmbeddingData) (h : R7EmbeddingOK X) :
    RectangularH3.SmallWide.Split172.Labels 593 X.m X.s 40 X.outside.length X.reserved.length where
  donor := offset593 X.base h.phys_bounds.1
  successor := offset593 X.succBase h.phys_bounds.2
  receiver := offset593 276 (by decide)
  ordinary := r7OutsideEmb X h
  reserved := r7ReservedEmb X h
  distinct := by
    rintro (i|(i|(i|i))) (j|(j|(j|j))) e
    all_goals simp only [Sum.elim_inl,Sum.elim_inr] at e
    all_goals have z := congrArg Fin.val e
    all_goals try simp only [offset593_val] at z
    all_goals have hi := i.isLt; have hj := j.isLt
    all_goals obtain ⟨a,b,c⟩ := h.intervals
    all_goals try have oi := get_outside_bounds7 X h _ (r7OutsideMembership X h i)
    all_goals try have oj := get_outside_bounds7 X h _ (r7OutsideMembership X h j)
    all_goals try simp only [Sum.inl.injEq,Sum.inr.injEq]
    all_goals
      first
      | exact Fin.ext (by omega)
      | exact (r7OutsideEmb X h).injective e
      | exfalso; omega

#print axioms r7FrozenLabels
end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169

def r7DonorUnitBank (s : Fin 14) : Array (Fin 26) :=
  (#[#[11],#[12,11],#[12,13,11],#[12,13,14,11],#[12,13,14,15,11],#[12,13,14,15,16,11],#[12,13,14,15,16,17,11],#[15,16,17,18,19,20,21,14],#[5],#[6,5],#[6,7,5],#[6,7,8,5],#[6,7,8,9,5],#[6,7,8,9,10,5]] : Array (Array (Fin 26)))[s.val]!

def r7DonorSurvivorBank (s : Fin 14) : Array (Fin 26) :=
  (#[#[12,13,14,15,16,17,18,19,20,21,22,23,24],#[13,14,15,16,17,18,19,20,21,22,23,24],#[14,15,16,17,18,19,20,21,22,23,24],#[15,16,17,18,19,20,21,22,23,24],#[16,17,18,19,20,21,22,23,24],#[17,18,19,20,21,22,23,24],#[18,19,20,21,22,23,24],#[22,23,24],#[6,7,8,9,10,11],#[7,8,9,10,11],#[8,9,10,11],#[9,10,11],#[10,11],#[11]] : Array (Array (Fin 26)))[s.val]!

def r7ExternalBank (s : Fin 14) : Array (Fin 26) :=
  (#[#[0,1,2,3,4,5,6,7,8,9,10,25],#[0,1,2,3,4,5,6,7,8,9,10,25],#[0,1,2,3,4,5,6,7,8,9,10,25],#[0,1,2,3,4,5,6,7,8,9,10,25],#[0,1,2,3,4,5,6,7,8,9,10,25],#[0,1,2,3,4,5,6,7,8,9,10,25],#[0,1,2,3,4,5,6,7,8,9,10,25],#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,25],#[0,1,2,3,4],#[0,1,2,3,4],#[0,1,2,3,4],#[0,1,2,3,4],#[0,1,2,3,4],#[0,1,2,3,4]] : Array (Array (Fin 26)))[s.val]!

def r7ReservedBank (s : Fin 14) : Array (Fin 26) :=
  (#[#[],#[],#[],#[],#[],#[],#[],#[],#[12,13,14,15,16,17,18,19,20,21,22,23,24,25],#[12,13,14,15,16,17,18,19,20,21,22,23,24,25],#[12,13,14,15,16,17,18,19,20,21,22,23,24,25],#[12,13,14,15,16,17,18,19,20,21,22,23,24,25],#[12,13,14,15,16,17,18,19,20,21,22,23,24,25],#[12,13,14,15,16,17,18,19,20,21,22,23,24,25]] : Array (Array (Fin 26)))[s.val]!


abbrev R7NestedBank (s : Fin 14) :=
  (Fin (r7DonorUnitBank s).size ⊕ Fin (r7DonorSurvivorBank s).size) ⊕
    (Fin (r7ExternalBank s).size ⊕ Fin (r7ReservedBank s).size)

def r7BankToReceipt (s : Fin 14) : R7NestedBank s → Fin 26 :=
  Sum.elim (Sum.elim (fun i => (r7DonorUnitBank s)[i.val])
                    (fun i => (r7DonorSurvivorBank s)[i.val]))
           (Sum.elim (fun i => (r7ExternalBank s)[i.val])
                    (fun i => (r7ReservedBank s)[i.val]))

set_option maxHeartbeats 3000000 in
theorem r7BankBijective (s : Fin 14) : Function.Bijective (r7BankToReceipt s) := by
  unfold Function.Bijective Function.Injective Function.Surjective
  fin_cases s <;> decide +kernel

noncomputable def r7NestedBankEquiv (s : Fin 14) : R7NestedBank s ≃ Fin 26 :=
  Equiv.ofBijective (r7BankToReceipt s) (r7BankBijective s)

/-- A banked rank chart may use this exact order (rather than a new chart).
The direction of the equivalence is bank to physical receipt. -/
def r7BankThird (s : Fin 14) (j : R7NestedBank s) : Fin 593 :=
  r7NestedThird s (r7BankToReceipt s j)

def r7BankMiddle (s : Fin 14) (j : R7NestedBank s) : Option ℕ :=
  r7ReceiptMiddleLiteral s (r7BankToReceipt s j)

#print axioms r7BankBijective
#print axioms r7NestedBankEquiv
end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169

theorem r7_bank_sizes (j : Fin 14) :
    let X := r7EmbeddingData j
    X.units.length = (r7DonorUnitBank j).size ∧
    X.survivors.length = (r7DonorSurvivorBank j).size ∧
    X.outside.length = (r7ExternalBank j).size ∧
    X.reserved.length = (r7ReservedBank j).size := by
  fin_cases j <;> decide +kernel

abbrev R7ActualBank (j : Fin 14) :=
  let X := r7EmbeddingData j
  (Fin X.units.length ⊕ Fin X.survivors.length) ⊕
    (Fin X.outside.length ⊕ Fin X.reserved.length)

def r7ActualBankTransport (j : Fin 14) : R7ActualBank j ≃ R7NestedBank j :=
  let h := r7_bank_sizes j
  Equiv.sumCongr (Equiv.sumCongr (finCongr h.1) (finCongr h.2.1))
    (Equiv.sumCongr (finCongr h.2.2.1) (finCongr h.2.2.2))

noncomputable def r7ActualBankEquiv (j : Fin 14) : R7ActualBank j ≃ Fin 26 :=
  (r7ActualBankTransport j).trans (r7NestedBankEquiv j)

#print axioms r7ActualBankEquiv
end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169

/-- Raw middle readback, distinct from the surviving combination coordinate
whose actual middle is expanded by the donor frame. -/
def r7BankActualMiddle (s : Fin 14) : R7ActualBank s → Option ℕ :=
  let X := r7EmbeddingData s
  Sum.elim
    (Sum.elim (fun i : Fin X.units.length => some (X.base+X.units[i.val]))
              (fun _ : Fin X.survivors.length => none))
    (Sum.elim (fun i : Fin X.outside.length => some X.outside[i.val])
              (fun i : Fin X.reserved.length => some (X.succBase+X.reserved[i.val])))

theorem r7BankBind (s : Fin 14) : ∀ j : R7ActualBank s,
    r7BankActualMiddle s j =
      r7ReceiptMiddleLiteral s (r7BankToReceipt s (r7ActualBankTransport s j)) := by
  fin_cases s <;> decide +kernel

theorem r7BankBind_equiv (s : Fin 14) (j : R7ActualBank s) :
    r7BankActualMiddle s j = r7ReceiptMiddleLiteral s (r7ActualBankEquiv s j) :=
  r7BankBind s j

#print axioms r7BankBind_equiv
end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split172
noncomputable section

abbrev R7FrozenReceiverFrame := Fin 40 ⊕ Fin 26 ≃ Fin 66
abbrev R7FrozenSuccessorFrame (j : Fin 14) :=
  let X := r7EmbeddingData j
  Fin X.s ⊕ Fin (66-X.s) ≃ Fin 66
abbrev R7FrozenDonorFrame (j : Fin 14) :=
  let X := r7EmbeddingData j
  Fin (66-X.s) ⊕ Fin 13 ≃ Fin X.m

def r7NestedLiteral (j : Fin 14) (S : R7FrozenSuccessorFrame j)
    (D : R7FrozenReceiverFrame) (E : R7FrozenDonorFrame j) :
    Matrix (Fin 26) (Fin 26) (MvPolynomial (RawVar 593 66) ℂ) :=
  let X := r7EmbeddingData j
  let h := r7_embedding_ok j
  frozenNestedMatrix (r7FrozenLabels X h) S D E (r7UnitsEmb X h)
    (r7SurvivesEmb X h) X.cutoff (r7ActualBankEquiv j)

theorem r7_nested_literal_local (j : Fin 14) (S : R7FrozenSuccessorFrame j)
    (D : R7FrozenReceiverFrame) (E : R7FrozenDonorFrame j)
    (hSD : ∀ u v, outPart S u≠outPart D v) :
    ∃ p : RawVar 593 66 → ℂ, (r7NestedLiteral j S D E).map (eval p)=1 := by
  let X := r7EmbeddingData j
  let h := r7_embedding_ok j
  obtain ⟨p, hp, _, _⟩ := frozen_nested_vandermonde_local
    (r7FrozenLabels X h) S D E (r7UnitsEmb X h) (r7SurvivesEmb X h) X.cutoff
    (r7ActualBankEquiv j) hSD h.m_eq h.cutoff_lo h.cutoff_hi (r7_units_cutoff X h)
  exact ⟨p,hp⟩

/-- The two successor charts are frozen by width before any evaluation. -/
theorem r7SuccessorSize (j : Fin 14) : (r7EmbeddingData j).s≤66 := by
  fin_cases j <;> decide +kernel

def r7SuccessorAtWidth (D : R7FrozenReceiverFrame) (n : ℕ)
    (hn : n≤66) (hcap : 66-n≤40) : Fin n ⊕ Fin (66-n) ≃ Fin 66 :=
  Classical.choose (choose_fixed_successor_frame (b:=66) (s:=n) (t:=40)
    D (Nat.add_sub_of_le hn) hcap)

def r7FixedS (D : R7FrozenReceiverFrame) (j : Fin 14) : R7FrozenSuccessorFrame j :=
  r7SuccessorAtWidth D (r7EmbeddingData j).s (r7SuccessorSize j) (r7_embedding_ok j).width

theorem r7_fixed_disj (D : R7FrozenReceiverFrame) (j : Fin 14)
    (u : Fin (66-(r7EmbeddingData j).s)) (v : Fin 26) :
    outPart (r7FixedS D j) u≠outPart D v :=
  Classical.choose_spec (choose_fixed_successor_frame (b:=66) (s:=(r7EmbeddingData j).s)
    (t:=40) D (Nat.add_sub_of_le (r7SuccessorSize j)) (r7_embedding_ok j).width) u v

theorem r7_chart_shape (j : Fin 14) :
    let X := r7EmbeddingData j
    if X.base=158 then X.m=39 ∧ X.s=40 else X.m=40 ∧ X.s=39 := by
  fin_cases j <;> decide +kernel

def r7FixedE (E4 : Fin 26 ⊕ Fin 13 ≃ Fin 39) (E5 : Fin 27 ⊕ Fin 13 ≃ Fin 40)
    (j : Fin 14) : R7FrozenDonorFrame j :=
  if h : (r7EmbeddingData j).base=158 then
    let h' := if_pos h ▸ r7_chart_shape j
    (by change Fin (66-(r7EmbeddingData j).s) ⊕ Fin 13 ≃ Fin (r7EmbeddingData j).m; rw [h'.1,h'.2]; exact E4)
  else
    let h' := if_neg h ▸ r7_chart_shape j
    (by change Fin (66-(r7EmbeddingData j).s) ⊕ Fin 13 ≃ Fin (r7EmbeddingData j).m; rw [h'.1,h'.2]; exact E5)

#print axioms r7FixedE
#print axioms r7_fixed_disj

#print axioms r7_nested_literal_local
end
end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split159.Pilot RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split172
noncomputable section

def r7BankRawEval (s : Fin 14) (S : R7FrozenSuccessorFrame s)
    (E : R7FrozenDonorFrame s) (x : Params→ℂ) (j : R7ActualBank s) : Coords 66 :=
  let X := r7EmbeddingData s
  let h := r7_embedding_ok s
  fun k => eval x (nestedRow (r7FrozenLabels X h) S E
    (r7UnitsEmb X h) (r7SurvivesEmb X h) X.cutoff j k)

private theorem r7_receiver_labels (s : Fin 14) :
    (r7FrozenLabels (r7EmbeddingData s) (r7_embedding_ok s)).receiver=lab roster 7 := by
  apply Function.Embedding.ext
  intro i
  exact Fin.ext ((roster_number 7 i).symm)

/-- Rank witness columns are evaluated at the actual shared middle tuple, using
the exact receipt column order, without reusing the local witness coordinates. -/
theorem r7_nested_middle_projected (s : Fin 14) (S : R7FrozenSuccessorFrame s)
    (D : R7FrozenReceiverFrame) (E : R7FrozenDonorFrame s) (x : Params→ℂ) (j : Fin 26) :
    vecMul (r7BankRawEval s S E x ((r7ActualBankEquiv s).symm j))
      (literalHeadQuotient (s:=40) (b:=66) D (labels (midRaw x) (lab roster 7))) =
      ((r7NestedLiteral s S D E).map (eval x)).col j := by
  have h := frozen_nested_column
    (r7FrozenLabels (r7EmbeddingData s) (r7_embedding_ok s)) S D E
    (r7UnitsEmb (r7EmbeddingData s) (r7_embedding_ok s))
    (r7SurvivesEmb (r7EmbeddingData s) (r7_embedding_ok s))
    (r7EmbeddingData s).cutoff (r7ActualBankEquiv s) x j
  dsimp only at h
  rw [r7_receiver_labels] at h
  exact h

#print axioms r7_nested_middle_projected
end
end RectangularH3.SmallWide.Split169
