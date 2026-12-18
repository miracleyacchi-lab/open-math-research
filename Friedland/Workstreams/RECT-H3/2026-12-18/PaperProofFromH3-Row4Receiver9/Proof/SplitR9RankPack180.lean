import Mathlib.Tactic.FinCases
import Mathlib.Logic.Equiv.Fin.Basic
import SplitFrozenNestedVandermonde172
import SplitFullChart165


namespace RectangularH3.SmallWide.Split169

def r9NestedSlots (s : Fin 13) : Fin 39 := (#[8,9,10,11,12,13,14,15,16,26,27,28,29] : Array (Fin 39))[s.val]!

def r9ReceiptMiddleLiteral (s : Fin 13) : Fin 26 → Option ℕ :=
  fun j => ((#[#[some 88,some 89,some 90,some 91,some 92,some 93,some 94,some 95,some 96,some 97,some 98,some 290,none,none,none,none,none,none,none,none,none,none,none,none,none,some 263],#[some 99,some 100,some 101,some 102,some 103,some 104,some 105,some 106,some 107,some 108,some 109,some 291,some 290,none,none,none,none,none,none,none,none,none,none,none,none,some 264],#[some 110,some 111,some 112,some 113,some 114,some 115,some 116,some 117,some 118,some 119,some 120,some 292,some 290,some 291,none,none,none,none,none,none,none,none,none,none,none,some 265],#[some 121,some 122,some 123,some 124,some 125,some 126,some 127,some 128,some 129,some 130,some 131,some 293,some 290,some 291,some 292,none,none,none,none,none,none,none,none,none,none,some 266],#[some 132,some 133,some 134,some 135,some 136,some 137,some 138,some 139,some 140,some 141,some 142,some 294,some 290,some 291,some 292,some 293,none,none,none,none,none,none,none,none,none,some 267],#[some 143,some 144,some 145,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 153,some 295,some 290,some 291,some 292,some 293,some 294,none,none,none,none,none,none,none,none,some 268],#[some 154,some 155,some 156,some 157,some 158,some 159,some 160,some 161,some 162,some 163,some 164,some 296,some 290,some 291,some 292,some 293,some 294,some 295,none,none,none,none,none,none,none,some 269],#[some 165,some 166,some 167,some 168,some 169,some 170,some 171,some 172,some 173,some 174,some 175,some 297,some 290,some 291,some 292,some 293,some 294,some 295,some 296,none,none,none,none,none,none,some 270],#[some 176,some 177,some 178,some 179,some 180,some 181,some 182,some 183,some 184,some 185,some 186,some 187,some 299,some 290,some 291,some 292,some 293,some 294,some 295,some 296,some 297,none,none,none,none,some 254],#[some 474,some 475,some 476,some 477,some 478,some 479,some 271,none,none,none,none,none,some 311,some 302,some 303,some 304,some 305,some 306,some 307,some 308,some 309,some 310,some 312,some 313,some 314,some 315],#[some 480,some 481,some 482,some 483,some 484,some 485,some 272,some 271,none,none,none,none,some 312,some 302,some 303,some 304,some 305,some 306,some 307,some 308,some 309,some 310,some 311,some 313,some 314,some 315],#[some 486,some 487,some 488,some 489,some 490,some 491,some 273,some 271,some 272,none,none,none,some 313,some 302,some 303,some 304,some 305,some 306,some 307,some 308,some 309,some 310,some 311,some 312,some 314,some 315],#[some 492,some 493,some 494,some 495,some 496,some 497,some 274,some 271,some 272,some 273,none,none,some 314,some 302,some 303,some 304,some 305,some 306,some 307,some 308,some 309,some 310,some 311,some 312,some 313,some 315]] : Array (Array (Option ℕ)))[s.val]!)[j.val]!

def r9NestedThird (s : Fin 13) : Fin 26 → Fin 593 :=
  fun j => ((#[#[88,89,90,91,92,93,94,95,96,97,98,290,290,290,290,290,290,290,290,290,290,290,290,290,290,263],#[99,100,101,102,103,104,105,106,107,108,109,291,291,291,291,291,291,291,291,291,291,291,291,291,291,264],#[110,111,112,113,114,115,116,117,118,119,120,292,292,292,292,292,292,292,292,292,292,292,292,292,292,265],#[121,122,123,124,125,126,127,128,129,130,131,293,293,293,293,293,293,293,293,293,293,293,293,293,293,266],#[132,133,134,135,136,137,138,139,140,141,142,294,294,294,294,294,294,294,294,294,294,294,294,294,294,267],#[143,144,145,146,147,148,149,150,151,152,153,295,295,295,295,295,295,295,295,295,295,295,295,295,295,268],#[154,155,156,157,158,159,160,161,162,163,164,296,296,296,296,296,296,296,296,296,296,296,296,296,296,269],#[165,166,167,168,169,170,171,172,173,174,175,297,297,297,297,297,297,297,297,297,297,297,297,297,297,270],#[176,177,178,179,180,181,182,183,184,185,186,187,299,299,299,299,299,299,299,299,299,299,299,299,299,254],#[474,475,476,477,478,479,271,271,271,271,271,271,311,311,311,311,311,311,311,311,311,311,311,311,311,311],#[480,481,482,483,484,485,272,272,272,272,272,272,312,312,312,312,312,312,312,312,312,312,312,312,312,312],#[486,487,488,489,490,491,273,273,273,273,273,273,313,313,313,313,313,313,313,313,313,313,313,313,313,313],#[492,493,494,495,496,497,274,274,274,274,274,274,314,314,314,314,314,314,314,314,314,314,314,314,314,314]] : Array (Array (Fin 593)))[s.val]!)[j.val]!

end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169

structure R9EmbeddingData where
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

def r9EmbeddingData : Fin 13 → R9EmbeddingData
  | 0 => ⟨40,39,276,316,14,[14],[0,1,2,3,4,5,6,7,8,9,10,11,12],[88,89,90,91,92,93,94,95,96,97,98,263],[]⟩
  | 1 => ⟨40,39,276,316,14,[14,15],[1,2,3,4,5,6,7,8,9,10,11,12],[99,100,101,102,103,104,105,106,107,108,109,264],[]⟩
  | 2 => ⟨40,39,276,316,14,[14,15,16],[2,3,4,5,6,7,8,9,10,11,12],[110,111,112,113,114,115,116,117,118,119,120,265],[]⟩
  | 3 => ⟨40,39,276,316,14,[14,15,16,17],[3,4,5,6,7,8,9,10,11,12],[121,122,123,124,125,126,127,128,129,130,131,266],[]⟩
  | 4 => ⟨40,39,276,316,14,[14,15,16,17,18],[4,5,6,7,8,9,10,11,12],[132,133,134,135,136,137,138,139,140,141,142,267],[]⟩
  | 5 => ⟨40,39,276,316,14,[14,15,16,17,18,19],[5,6,7,8,9,10,11,12],[143,144,145,146,147,148,149,150,151,152,153,268],[]⟩
  | 6 => ⟨40,39,276,316,14,[14,15,16,17,18,19,20],[6,7,8,9,10,11,12],[154,155,156,157,158,159,160,161,162,163,164,269],[]⟩
  | 7 => ⟨40,39,276,316,14,[14,15,16,17,18,19,20,21],[7,8,9,10,11,12],[165,166,167,168,169,170,171,172,173,174,175,270],[]⟩
  | 8 => ⟨40,39,276,316,14,[14,15,16,17,18,19,20,21,23],[9,10,11,12],[176,177,178,179,180,181,182,183,184,185,186,187,254],[]⟩
  | 9 => ⟨39,40,237,276,26,[34],[8,9,10,11,12],[474,475,476,477,478,479],[35,26,27,28,29,30,31,32,33,34,36,37,38,39]⟩
  | 10 => ⟨39,40,237,276,26,[34,35],[9,10,11,12],[480,481,482,483,484,485],[36,26,27,28,29,30,31,32,33,34,35,37,38,39]⟩
  | 11 => ⟨39,40,237,276,26,[34,35,36],[10,11,12],[486,487,488,489,490,491],[37,26,27,28,29,30,31,32,33,34,35,36,38,39]⟩
  | 12 => ⟨39,40,237,276,26,[34,35,36,37],[11,12],[492,493,494,495,496,497],[38,26,27,28,29,30,31,32,33,34,35,36,37,39]⟩
  | _ => default


/-- Ledger constraints checked once per actual seat, not pairwise across the large label set. -/
structure R9EmbeddingOK (X : R9EmbeddingData) : Prop where
  m_eq : (66-X.s)+13=X.m
  width : 66-X.s ≤ 40
  cutoff_lo : 13 ≤ X.cutoff
  cutoff_hi : X.cutoff ≤ X.m
  bank_sum : (X.units.length+X.survivors.length)+(X.outside.length+X.reserved.length)=26
  phys_bounds : X.base+X.m ≤ 593 ∧ X.succBase+X.s ≤ 593
  intervals :
    (X.base+X.m ≤ X.succBase ∨ X.succBase+X.s ≤ X.base) ∧
    (X.base+X.m ≤ 355 ∨ 395 ≤ X.base) ∧
    (X.succBase+X.s ≤ 355 ∨ 395 ≤ X.succBase)
  units_nd : X.units.Nodup
  survives_nd : X.survivors.Nodup
  outside_nd : X.outside.Nodup
  reserved_nd : X.reserved.Nodup
  units_ok : X.units.all (fun j => (X.cutoff≤j) && (j<X.m))=true
  survives_ok : X.survivors.all (fun j => j<13)=true
  outside_ok : X.outside.all (fun j => (j<593) &&
    ((j<X.base)||(X.base+X.m≤j)) &&
    ((j<X.succBase)||(X.succBase+X.s≤j)) &&
    ((j<355)||(395≤j)))=true
  reserved_ok : X.reserved.all (fun j => j<X.s)=true

set_option maxHeartbeats 3000000 in
theorem r9_embedding_ok (j : Fin 13) : R9EmbeddingOK (r9EmbeddingData j) := by
  fin_cases j <;> constructor <;> decide +kernel

private theorem get_mem_exact9 (L : List ℕ) (j : Fin L.length) : L[j.val] ∈ L :=
  List.getElem_mem j.isLt

def embedList9 (L : List ℕ) (n : ℕ) (hnd : L.Nodup)
    (h : ∀ j ∈ L, j<n) : Fin L.length ↪ Fin n where
  toFun j := ⟨L[j.val],h _ (get_mem_exact9 L j)⟩
  inj' := fun i j he => Fin.ext ((List.getElem_inj hnd).mp (congrArg Fin.val he))

theorem get_units_bounds9 (X : R9EmbeddingData) (h : R9EmbeddingOK X)
    (j : ℕ) (hj : j∈X.units) : X.cutoff≤j ∧ j<X.m := by
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using List.all_eq_true.mp h.units_ok j hj

theorem get_outside_bounds9 (X : R9EmbeddingData) (h : R9EmbeddingOK X)
    (j : ℕ) (hj : j∈X.outside) :
    ((j<593 ∧ (j<X.base ∨ X.base+X.m≤j)) ∧
      (j<X.succBase ∨ X.succBase+X.s≤j)) ∧
      (j<355 ∨ 395≤j) := by
  simpa only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] using List.all_eq_true.mp h.outside_ok j hj

def r9UnitsEmb (X : R9EmbeddingData) (h : R9EmbeddingOK X) : Fin X.units.length ↪ Fin X.m :=
  embedList9 X.units X.m h.units_nd fun j hj => (get_units_bounds9 X h j hj).2

theorem r9_units_cutoff (X : R9EmbeddingData) (h : R9EmbeddingOK X) (j : Fin X.units.length) :
    X.cutoff≤(r9UnitsEmb X h j).val :=
  (get_units_bounds9 X h _ (get_mem_exact9 X.units j)).1

def r9SurvivesEmb (X : R9EmbeddingData) (h : R9EmbeddingOK X) :
    Fin X.survivors.length ↪ Fin 13 :=
  embedList9 X.survivors 13 h.survives_nd fun j hj => by
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp h.survives_ok j hj

def r9ReservedEmb (X : R9EmbeddingData) (h : R9EmbeddingOK X) :
    Fin X.reserved.length ↪ Fin X.s :=
  embedList9 X.reserved X.s h.reserved_nd fun j hj => by
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp h.reserved_ok j hj

def r9OutsideEmb (X : R9EmbeddingData) (h : R9EmbeddingOK X) :
    Fin X.outside.length ↪ Fin 593 :=
  embedList9 X.outside 593 h.outside_nd fun j hj => (get_outside_bounds9 X h j hj).1.1.1

#print axioms r9_embedding_ok
#print axioms r9UnitsEmb
end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169

private def offset593 {n : ℕ} (a : ℕ) (h : a+n≤593) : Fin n ↪ Fin 593 where
  toFun j := ⟨a+j.val, by have := j.isLt; omega⟩
  inj' := by
    intro i j e
    exact Fin.ext (by have e' := congrArg Fin.val e; change a+i.val=a+j.val at e'; omega)

private theorem offset593_val {n : ℕ} (a : ℕ) (h : a+n≤593) (j : Fin n) :
    (offset593 a h j).val=a+j.val := rfl

theorem r9OutsideMembership (X : R9EmbeddingData) (h : R9EmbeddingOK X) (j : Fin X.outside.length) :
    (r9OutsideEmb X h j).val∈X.outside := List.getElem_mem j.isLt

def r9FrozenLabels (X : R9EmbeddingData) (h : R9EmbeddingOK X) :
    RectangularH3.SmallWide.Split172.Labels 593 X.m X.s 40 X.outside.length X.reserved.length where
  donor := offset593 X.base h.phys_bounds.1
  successor := offset593 X.succBase h.phys_bounds.2
  receiver := offset593 355 (by decide)
  ordinary := r9OutsideEmb X h
  reserved := r9ReservedEmb X h
  distinct := by
    rintro (i|(i|(i|i))) (j|(j|(j|j))) e
    all_goals simp only [Sum.elim_inl,Sum.elim_inr] at e
    all_goals have z := congrArg Fin.val e
    all_goals try simp only [offset593_val] at z
    all_goals have hi := i.isLt; have hj := j.isLt
    all_goals obtain ⟨a,b,c⟩ := h.intervals
    all_goals try have oi := get_outside_bounds9 X h _ (r9OutsideMembership X h i)
    all_goals try have oj := get_outside_bounds9 X h _ (r9OutsideMembership X h j)
    all_goals try simp only [Sum.inl.injEq,Sum.inr.injEq]
    all_goals
      first
      | exact Fin.ext (by omega)
      | exact (r9OutsideEmb X h).injective e
      | exfalso; omega

#print axioms r9FrozenLabels
end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169

def r9DonorUnitBank (s : Fin 13) : Array (Fin 26) :=
  (#[#[11],#[12,11],#[12,13,11],#[12,13,14,11],#[12,13,14,15,11],#[12,13,14,15,16,11],#[12,13,14,15,16,17,11],#[12,13,14,15,16,17,18,11],#[13,14,15,16,17,18,19,20,12],#[6],#[7,6],#[7,8,6],#[7,8,9,6]] : Array (Array (Fin 26)))[s.val]!

def r9DonorSurvivorBank (s : Fin 13) : Array (Fin 26) :=
  (#[#[12,13,14,15,16,17,18,19,20,21,22,23,24],#[13,14,15,16,17,18,19,20,21,22,23,24],#[14,15,16,17,18,19,20,21,22,23,24],#[15,16,17,18,19,20,21,22,23,24],#[16,17,18,19,20,21,22,23,24],#[17,18,19,20,21,22,23,24],#[18,19,20,21,22,23,24],#[19,20,21,22,23,24],#[21,22,23,24],#[7,8,9,10,11],#[8,9,10,11],#[9,10,11],#[10,11]] : Array (Array (Fin 26)))[s.val]!

def r9ExternalBank (s : Fin 13) : Array (Fin 26) :=
  (#[#[0,1,2,3,4,5,6,7,8,9,10,25],#[0,1,2,3,4,5,6,7,8,9,10,25],#[0,1,2,3,4,5,6,7,8,9,10,25],#[0,1,2,3,4,5,6,7,8,9,10,25],#[0,1,2,3,4,5,6,7,8,9,10,25],#[0,1,2,3,4,5,6,7,8,9,10,25],#[0,1,2,3,4,5,6,7,8,9,10,25],#[0,1,2,3,4,5,6,7,8,9,10,25],#[0,1,2,3,4,5,6,7,8,9,10,11,25],#[0,1,2,3,4,5],#[0,1,2,3,4,5],#[0,1,2,3,4,5],#[0,1,2,3,4,5]] : Array (Array (Fin 26)))[s.val]!

def r9ReservedBank (s : Fin 13) : Array (Fin 26) :=
  (#[#[],#[],#[],#[],#[],#[],#[],#[],#[],#[12,13,14,15,16,17,18,19,20,21,22,23,24,25],#[12,13,14,15,16,17,18,19,20,21,22,23,24,25],#[12,13,14,15,16,17,18,19,20,21,22,23,24,25],#[12,13,14,15,16,17,18,19,20,21,22,23,24,25]] : Array (Array (Fin 26)))[s.val]!


abbrev R9NestedBank (s : Fin 13) :=
  (Fin (r9DonorUnitBank s).size ⊕ Fin (r9DonorSurvivorBank s).size) ⊕
    (Fin (r9ExternalBank s).size ⊕ Fin (r9ReservedBank s).size)

def r9BankToReceipt (s : Fin 13) : R9NestedBank s → Fin 26 :=
  Sum.elim (Sum.elim (fun i => (r9DonorUnitBank s)[i.val])
                    (fun i => (r9DonorSurvivorBank s)[i.val]))
           (Sum.elim (fun i => (r9ExternalBank s)[i.val])
                    (fun i => (r9ReservedBank s)[i.val]))

set_option maxHeartbeats 3000000 in
theorem r9BankBijective (s : Fin 13) : Function.Bijective (r9BankToReceipt s) := by
  unfold Function.Bijective Function.Injective Function.Surjective
  fin_cases s <;> decide +kernel

noncomputable def r9NestedBankEquiv (s : Fin 13) : R9NestedBank s ≃ Fin 26 :=
  Equiv.ofBijective (r9BankToReceipt s) (r9BankBijective s)

/-- A banked rank chart may use this exact order (rather than a new chart).
The direction of the equivalence is bank to physical receipt. -/
def r9BankThird (s : Fin 13) (j : R9NestedBank s) : Fin 593 :=
  r9NestedThird s (r9BankToReceipt s j)

def r9BankMiddle (s : Fin 13) (j : R9NestedBank s) : Option ℕ :=
  r9ReceiptMiddleLiteral s (r9BankToReceipt s j)

#print axioms r9BankBijective
#print axioms r9NestedBankEquiv
end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169

theorem r9_bank_sizes (j : Fin 13) :
    let X := r9EmbeddingData j
    X.units.length = (r9DonorUnitBank j).size ∧
    X.survivors.length = (r9DonorSurvivorBank j).size ∧
    X.outside.length = (r9ExternalBank j).size ∧
    X.reserved.length = (r9ReservedBank j).size := by
  fin_cases j <;> decide +kernel

abbrev R9ActualBank (j : Fin 13) :=
  let X := r9EmbeddingData j
  (Fin X.units.length ⊕ Fin X.survivors.length) ⊕
    (Fin X.outside.length ⊕ Fin X.reserved.length)

def r9ActualBankTransport (j : Fin 13) : R9ActualBank j ≃ R9NestedBank j :=
  let h := r9_bank_sizes j
  Equiv.sumCongr (Equiv.sumCongr (finCongr h.1) (finCongr h.2.1))
    (Equiv.sumCongr (finCongr h.2.2.1) (finCongr h.2.2.2))

noncomputable def r9ActualBankEquiv (j : Fin 13) : R9ActualBank j ≃ Fin 26 :=
  (r9ActualBankTransport j).trans (r9NestedBankEquiv j)

#print axioms r9ActualBankEquiv
end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169

/-- Raw middle readback, distinct from the surviving combination coordinate
whose actual middle is expanded by the donor frame. -/
def r9BankActualMiddle (s : Fin 13) : R9ActualBank s → Option ℕ :=
  let X := r9EmbeddingData s
  Sum.elim
    (Sum.elim (fun i : Fin X.units.length => some (X.base+X.units[i.val]))
              (fun _ : Fin X.survivors.length => none))
    (Sum.elim (fun i : Fin X.outside.length => some X.outside[i.val])
              (fun i : Fin X.reserved.length => some (X.succBase+X.reserved[i.val])))

theorem r9BankBind (s : Fin 13) : ∀ j : R9ActualBank s,
    r9BankActualMiddle s j =
      r9ReceiptMiddleLiteral s (r9BankToReceipt s (r9ActualBankTransport s j)) := by
  fin_cases s <;> decide +kernel

theorem r9BankBind_equiv (s : Fin 13) (j : R9ActualBank s) :
    r9BankActualMiddle s j = r9ReceiptMiddleLiteral s (r9ActualBankEquiv s j) :=
  r9BankBind s j

#print axioms r9BankBind_equiv
end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split172
noncomputable section

abbrev R9FrozenReceiverFrame := Fin 40 ⊕ Fin 26 ≃ Fin 66
abbrev R9FrozenSuccessorFrame (j : Fin 13) :=
  let X := r9EmbeddingData j
  Fin X.s ⊕ Fin (66-X.s) ≃ Fin 66
abbrev R9FrozenDonorFrame (j : Fin 13) :=
  let X := r9EmbeddingData j
  Fin (66-X.s) ⊕ Fin 13 ≃ Fin X.m

def r9NestedLiteral (j : Fin 13) (S : R9FrozenSuccessorFrame j)
    (D : R9FrozenReceiverFrame) (E : R9FrozenDonorFrame j) :
    Matrix (Fin 26) (Fin 26) (MvPolynomial (RawVar 593 66) ℂ) :=
  let X := r9EmbeddingData j
  let h := r9_embedding_ok j
  frozenNestedMatrix (r9FrozenLabels X h) S D E (r9UnitsEmb X h)
    (r9SurvivesEmb X h) X.cutoff (r9ActualBankEquiv j)

theorem r9_nested_literal_local (j : Fin 13) (S : R9FrozenSuccessorFrame j)
    (D : R9FrozenReceiverFrame) (E : R9FrozenDonorFrame j)
    (hSD : ∀ u v, outPart S u≠outPart D v) :
    ∃ p : RawVar 593 66 → ℂ, (r9NestedLiteral j S D E).map (eval p)=1 := by
  let X := r9EmbeddingData j
  let h := r9_embedding_ok j
  obtain ⟨p, hp, _, _⟩ := frozen_nested_vandermonde_local
    (r9FrozenLabels X h) S D E (r9UnitsEmb X h) (r9SurvivesEmb X h) X.cutoff
    (r9ActualBankEquiv j) hSD h.m_eq h.cutoff_lo h.cutoff_hi (r9_units_cutoff X h)
  exact ⟨p,hp⟩

/-- The two successor charts are frozen by width before any evaluation. -/
theorem r9SuccessorSize (j : Fin 13) : (r9EmbeddingData j).s≤66 := by
  fin_cases j <;> decide +kernel

def r9SuccessorAtWidth (D : R9FrozenReceiverFrame) (n : ℕ)
    (hn : n≤66) (hcap : 66-n≤40) : Fin n ⊕ Fin (66-n) ≃ Fin 66 :=
  Classical.choose (choose_fixed_successor_frame (b:=66) (s:=n) (t:=40)
    D (Nat.add_sub_of_le hn) hcap)

def r9FixedS (D : R9FrozenReceiverFrame) (j : Fin 13) : R9FrozenSuccessorFrame j :=
  r9SuccessorAtWidth D (r9EmbeddingData j).s (r9SuccessorSize j) (r9_embedding_ok j).width

theorem r9_fixed_disj (D : R9FrozenReceiverFrame) (j : Fin 13)
    (u : Fin (66-(r9EmbeddingData j).s)) (v : Fin 26) :
    outPart (r9FixedS D j) u≠outPart D v :=
  Classical.choose_spec (choose_fixed_successor_frame (b:=66) (s:=(r9EmbeddingData j).s)
    (t:=40) D (Nat.add_sub_of_le (r9SuccessorSize j)) (r9_embedding_ok j).width) u v

theorem r9_chart_shape (j : Fin 13) :
    let X := r9EmbeddingData j
    if X.base=237 then X.m=39 ∧ X.s=40 else X.m=40 ∧ X.s=39 := by
  fin_cases j <;> decide +kernel

def r9FixedE (E6 : Fin 26 ⊕ Fin 13 ≃ Fin 39) (E7 : Fin 27 ⊕ Fin 13 ≃ Fin 40)
    (j : Fin 13) : R9FrozenDonorFrame j :=
  if h : (r9EmbeddingData j).base=237 then
    let h' := if_pos h ▸ r9_chart_shape j
    (by change Fin (66-(r9EmbeddingData j).s) ⊕ Fin 13 ≃ Fin (r9EmbeddingData j).m; rw [h'.1,h'.2]; exact E6)
  else
    let h' := if_neg h ▸ r9_chart_shape j
    (by change Fin (66-(r9EmbeddingData j).s) ⊕ Fin 13 ≃ Fin (r9EmbeddingData j).m; rw [h'.1,h'.2]; exact E7)

#print axioms r9FixedE
#print axioms r9_fixed_disj

#print axioms r9_nested_literal_local
end
end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split159.Pilot RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split172
noncomputable section

def r9BankRawEval (s : Fin 13) (S : R9FrozenSuccessorFrame s)
    (E : R9FrozenDonorFrame s) (x : Params→ℂ) (j : R9ActualBank s) : Coords 66 :=
  let X := r9EmbeddingData s
  let h := r9_embedding_ok s
  fun k => eval x (nestedRow (r9FrozenLabels X h) S E
    (r9UnitsEmb X h) (r9SurvivesEmb X h) X.cutoff j k)

private theorem r9_receiver_labels (s : Fin 13) :
    (r9FrozenLabels (r9EmbeddingData s) (r9_embedding_ok s)).receiver=lab roster 9 := by
  apply Function.Embedding.ext
  intro i
  exact Fin.ext ((roster_number 9 i).symm)

/-- Rank witness columns are evaluated at the actual shared middle tuple, using
the exact receipt column order, without reusing the local witness coordinates. -/
theorem r9_nested_middle_projected (s : Fin 13) (S : R9FrozenSuccessorFrame s)
    (D : R9FrozenReceiverFrame) (E : R9FrozenDonorFrame s) (x : Params→ℂ) (j : Fin 26) :
    vecMul (r9BankRawEval s S E x ((r9ActualBankEquiv s).symm j))
      (literalHeadQuotient (s:=40) (b:=66) D (labels (midRaw x) (lab roster 9))) =
      ((r9NestedLiteral s S D E).map (eval x)).col j := by
  have h := frozen_nested_column
    (r9FrozenLabels (r9EmbeddingData s) (r9_embedding_ok s)) S D E
    (r9UnitsEmb (r9EmbeddingData s) (r9_embedding_ok s))
    (r9SurvivesEmb (r9EmbeddingData s) (r9_embedding_ok s))
    (r9EmbeddingData s).cutoff (r9ActualBankEquiv s) x j
  dsimp only at h
  rw [r9_receiver_labels] at h
  exact h

#print axioms r9_nested_middle_projected
end
end RectangularH3.SmallWide.Split169
