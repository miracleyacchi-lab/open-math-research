import Mathlib.Tactic.FinCases
import Mathlib.Logic.Equiv.Fin.Basic
import SplitFrozenNestedVandermonde172
import SplitFullChart165


namespace RectangularH3.SmallWide.Split169

def r11NestedSlots (s : Fin 11) : Fin 39 := (#[9,10,11,12,13,14,15,16,17,26,27] : Array (Fin 39))[s.val]!

def r11ReceiptMiddleLiteral (s : Fin 11) : Fin 26 → Option ℕ :=
  fun j => ((#[#[some 99,some 100,some 101,some 102,some 103,some 104,some 105,some 106,some 107,some 108,some 109,some 369,none,none,none,none,none,none,none,none,none,none,none,none,none,some 342],#[some 110,some 111,some 112,some 113,some 114,some 115,some 116,some 117,some 118,some 119,some 120,some 370,some 369,none,none,none,none,none,none,none,none,none,none,none,none,some 343],#[some 121,some 122,some 123,some 124,some 125,some 126,some 127,some 128,some 129,some 130,some 131,some 371,some 369,some 370,none,none,none,none,none,none,none,none,none,none,none,some 344],#[some 132,some 133,some 134,some 135,some 136,some 137,some 138,some 139,some 140,some 141,some 142,some 372,some 369,some 370,some 371,none,none,none,none,none,none,none,none,none,none,some 345],#[some 143,some 144,some 145,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 153,some 373,some 369,some 370,some 371,some 372,none,none,none,none,none,none,none,none,none,some 346],#[some 154,some 155,some 156,some 157,some 158,some 159,some 160,some 161,some 162,some 163,some 164,some 374,some 369,some 370,some 371,some 372,some 373,none,none,none,none,none,none,none,none,some 347],#[some 165,some 166,some 167,some 168,some 169,some 170,some 171,some 172,some 173,some 174,some 175,some 375,some 369,some 370,some 371,some 372,some 373,some 374,none,none,none,none,none,none,none,some 348],#[some 176,some 177,some 178,some 179,some 180,some 181,some 182,some 183,some 184,some 185,some 186,some 376,some 369,some 370,some 371,some 372,some 373,some 374,some 375,none,none,none,none,none,none,some 349],#[some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 377,some 369,some 370,some 371,some 372,some 373,some 374,some 375,some 376,none,none,none,none,none,some 350],#[some 304,some 305,some 306,some 307,some 308,some 309,some 310,some 351,none,none,none,none,some 392,some 381,some 382,some 383,some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 391,some 393,some 394],#[some 311,some 312,some 313,some 314,some 315,some 474,some 475,some 352,some 351,none,none,none,some 393,some 381,some 382,some 383,some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 391,some 392,some 394]] : Array (Array (Option ℕ)))[s.val]!)[j.val]!

def r11NestedThird (s : Fin 11) : Fin 26 → Fin 593 :=
  fun j => ((#[#[99,100,101,102,103,104,105,106,107,108,109,369,369,369,369,369,369,369,369,369,369,369,369,369,369,342],#[110,111,112,113,114,115,116,117,118,119,120,370,370,370,370,370,370,370,370,370,370,370,370,370,370,343],#[121,122,123,124,125,126,127,128,129,130,131,371,371,371,371,371,371,371,371,371,371,371,371,371,371,344],#[132,133,134,135,136,137,138,139,140,141,142,372,372,372,372,372,372,372,372,372,372,372,372,372,372,345],#[143,144,145,146,147,148,149,150,151,152,153,373,373,373,373,373,373,373,373,373,373,373,373,373,373,346],#[154,155,156,157,158,159,160,161,162,163,164,374,374,374,374,374,374,374,374,374,374,374,374,374,374,347],#[165,166,167,168,169,170,171,172,173,174,175,375,375,375,375,375,375,375,375,375,375,375,375,375,375,348],#[176,177,178,179,180,181,182,183,184,185,186,376,376,376,376,376,376,376,376,376,376,376,376,376,376,349],#[187,188,189,190,191,192,193,194,195,196,197,377,377,377,377,377,377,377,377,377,377,377,377,377,377,350],#[304,305,306,307,308,309,310,351,351,351,351,351,392,392,392,392,392,392,392,392,392,392,392,392,392,392],#[311,312,313,314,315,474,475,352,352,352,352,352,393,393,393,393,393,393,393,393,393,393,393,393,393,393]] : Array (Array (Fin 593)))[s.val]!)[j.val]!

end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169

structure R11EmbeddingData where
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

def r11EmbeddingData : Fin 11 → R11EmbeddingData
  | 0 => ⟨40,39,355,395,14,[14],[0,1,2,3,4,5,6,7,8,9,10,11,12],[99,100,101,102,103,104,105,106,107,108,109,342],[]⟩
  | 1 => ⟨40,39,355,395,14,[14,15],[1,2,3,4,5,6,7,8,9,10,11,12],[110,111,112,113,114,115,116,117,118,119,120,343],[]⟩
  | 2 => ⟨40,39,355,395,14,[14,15,16],[2,3,4,5,6,7,8,9,10,11,12],[121,122,123,124,125,126,127,128,129,130,131,344],[]⟩
  | 3 => ⟨40,39,355,395,14,[14,15,16,17],[3,4,5,6,7,8,9,10,11,12],[132,133,134,135,136,137,138,139,140,141,142,345],[]⟩
  | 4 => ⟨40,39,355,395,14,[14,15,16,17,18],[4,5,6,7,8,9,10,11,12],[143,144,145,146,147,148,149,150,151,152,153,346],[]⟩
  | 5 => ⟨40,39,355,395,14,[14,15,16,17,18,19],[5,6,7,8,9,10,11,12],[154,155,156,157,158,159,160,161,162,163,164,347],[]⟩
  | 6 => ⟨40,39,355,395,14,[14,15,16,17,18,19,20],[6,7,8,9,10,11,12],[165,166,167,168,169,170,171,172,173,174,175,348],[]⟩
  | 7 => ⟨40,39,355,395,14,[14,15,16,17,18,19,20,21],[7,8,9,10,11,12],[176,177,178,179,180,181,182,183,184,185,186,349],[]⟩
  | 8 => ⟨40,39,355,395,14,[14,15,16,17,18,19,20,21,22],[8,9,10,11,12],[187,188,189,190,191,192,193,194,195,196,197,350],[]⟩
  | 9 => ⟨39,40,316,355,26,[35],[9,10,11,12],[304,305,306,307,308,309,310],[37,26,27,28,29,30,31,32,33,34,35,36,38,39]⟩
  | 10 => ⟨39,40,316,355,26,[35,36],[10,11,12],[311,312,313,314,315,474,475],[38,26,27,28,29,30,31,32,33,34,35,36,37,39]⟩
  | _ => default


/-- Ledger constraints checked once per actual seat, not pairwise across the large label set. -/
structure R11EmbeddingOK (X : R11EmbeddingData) : Prop where
  m_eq : (66-X.s)+13=X.m
  width : 66-X.s ≤ 40
  cutoff_lo : 13 ≤ X.cutoff
  cutoff_hi : X.cutoff ≤ X.m
  bank_sum : (X.units.length+X.survivors.length)+(X.outside.length+X.reserved.length)=26
  phys_bounds : X.base+X.m ≤ 593 ∧ X.succBase+X.s ≤ 593
  intervals :
    (X.base+X.m ≤ X.succBase ∨ X.succBase+X.s ≤ X.base) ∧
    (X.base+X.m ≤ 434 ∨ 474 ≤ X.base) ∧
    (X.succBase+X.s ≤ 434 ∨ 474 ≤ X.succBase)
  units_nd : X.units.Nodup
  survives_nd : X.survivors.Nodup
  outside_nd : X.outside.Nodup
  reserved_nd : X.reserved.Nodup
  units_ok : X.units.all (fun j => (X.cutoff≤j) && (j<X.m))=true
  survives_ok : X.survivors.all (fun j => j<13)=true
  outside_ok : X.outside.all (fun j => (j<593) &&
    ((j<X.base)||(X.base+X.m≤j)) &&
    ((j<X.succBase)||(X.succBase+X.s≤j)) &&
    ((j<434)||(474≤j)))=true
  reserved_ok : X.reserved.all (fun j => j<X.s)=true

set_option maxHeartbeats 3000000 in
theorem r11_embedding_ok (j : Fin 11) : R11EmbeddingOK (r11EmbeddingData j) := by
  fin_cases j <;> constructor <;> decide +kernel

private theorem get_mem_exact11 (L : List ℕ) (j : Fin L.length) : L[j.val] ∈ L :=
  List.getElem_mem j.isLt

def embedList11 (L : List ℕ) (n : ℕ) (hnd : L.Nodup)
    (h : ∀ j ∈ L, j<n) : Fin L.length ↪ Fin n where
  toFun j := ⟨L[j.val],h _ (get_mem_exact11 L j)⟩
  inj' := fun i j he => Fin.ext ((List.getElem_inj hnd).mp (congrArg Fin.val he))

theorem get_units_bounds11 (X : R11EmbeddingData) (h : R11EmbeddingOK X)
    (j : ℕ) (hj : j∈X.units) : X.cutoff≤j ∧ j<X.m := by
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using List.all_eq_true.mp h.units_ok j hj

theorem get_outside_bounds11 (X : R11EmbeddingData) (h : R11EmbeddingOK X)
    (j : ℕ) (hj : j∈X.outside) :
    ((j<593 ∧ (j<X.base ∨ X.base+X.m≤j)) ∧
      (j<X.succBase ∨ X.succBase+X.s≤j)) ∧
      (j<434 ∨ 474≤j) := by
  simpa only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] using List.all_eq_true.mp h.outside_ok j hj

def r11UnitsEmb (X : R11EmbeddingData) (h : R11EmbeddingOK X) : Fin X.units.length ↪ Fin X.m :=
  embedList11 X.units X.m h.units_nd fun j hj => (get_units_bounds11 X h j hj).2

theorem r11_units_cutoff (X : R11EmbeddingData) (h : R11EmbeddingOK X) (j : Fin X.units.length) :
    X.cutoff≤(r11UnitsEmb X h j).val :=
  (get_units_bounds11 X h _ (get_mem_exact11 X.units j)).1

def r11SurvivesEmb (X : R11EmbeddingData) (h : R11EmbeddingOK X) :
    Fin X.survivors.length ↪ Fin 13 :=
  embedList11 X.survivors 13 h.survives_nd fun j hj => by
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp h.survives_ok j hj

def r11ReservedEmb (X : R11EmbeddingData) (h : R11EmbeddingOK X) :
    Fin X.reserved.length ↪ Fin X.s :=
  embedList11 X.reserved X.s h.reserved_nd fun j hj => by
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp h.reserved_ok j hj

def r11OutsideEmb (X : R11EmbeddingData) (h : R11EmbeddingOK X) :
    Fin X.outside.length ↪ Fin 593 :=
  embedList11 X.outside 593 h.outside_nd fun j hj => (get_outside_bounds11 X h j hj).1.1.1

#print axioms r11_embedding_ok
#print axioms r11UnitsEmb
end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169

private def offset593 {n : ℕ} (a : ℕ) (h : a+n≤593) : Fin n ↪ Fin 593 where
  toFun j := ⟨a+j.val, by have := j.isLt; omega⟩
  inj' := by
    intro i j e
    exact Fin.ext (by have e' := congrArg Fin.val e; change a+i.val=a+j.val at e'; omega)

private theorem offset593_val {n : ℕ} (a : ℕ) (h : a+n≤593) (j : Fin n) :
    (offset593 a h j).val=a+j.val := rfl

theorem r11OutsideMembership (X : R11EmbeddingData) (h : R11EmbeddingOK X) (j : Fin X.outside.length) :
    (r11OutsideEmb X h j).val∈X.outside := List.getElem_mem j.isLt

def r11FrozenLabels (X : R11EmbeddingData) (h : R11EmbeddingOK X) :
    RectangularH3.SmallWide.Split172.Labels 593 X.m X.s 40 X.outside.length X.reserved.length where
  donor := offset593 X.base h.phys_bounds.1
  successor := offset593 X.succBase h.phys_bounds.2
  receiver := offset593 434 (by decide)
  ordinary := r11OutsideEmb X h
  reserved := r11ReservedEmb X h
  distinct := by
    rintro (i|(i|(i|i))) (j|(j|(j|j))) e
    all_goals simp only [Sum.elim_inl,Sum.elim_inr] at e
    all_goals have z := congrArg Fin.val e
    all_goals try simp only [offset593_val] at z
    all_goals have hi := i.isLt; have hj := j.isLt
    all_goals obtain ⟨a,b,c⟩ := h.intervals
    all_goals try have oi := get_outside_bounds11 X h _ (r11OutsideMembership X h i)
    all_goals try have oj := get_outside_bounds11 X h _ (r11OutsideMembership X h j)
    all_goals try simp only [Sum.inl.injEq,Sum.inr.injEq]
    all_goals
      first
      | exact Fin.ext (by omega)
      | exact (r11OutsideEmb X h).injective e
      | exfalso; omega

#print axioms r11FrozenLabels
end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169

def r11DonorUnitBank (s : Fin 11) : Array (Fin 26) :=
  (#[#[11],#[12,11],#[12,13,11],#[12,13,14,11],#[12,13,14,15,11],#[12,13,14,15,16,11],#[12,13,14,15,16,17,11],#[12,13,14,15,16,17,18,11],#[12,13,14,15,16,17,18,19,11],#[7],#[8,7]] : Array (Array (Fin 26)))[s.val]!

def r11DonorSurvivorBank (s : Fin 11) : Array (Fin 26) :=
  (#[#[12,13,14,15,16,17,18,19,20,21,22,23,24],#[13,14,15,16,17,18,19,20,21,22,23,24],#[14,15,16,17,18,19,20,21,22,23,24],#[15,16,17,18,19,20,21,22,23,24],#[16,17,18,19,20,21,22,23,24],#[17,18,19,20,21,22,23,24],#[18,19,20,21,22,23,24],#[19,20,21,22,23,24],#[20,21,22,23,24],#[8,9,10,11],#[9,10,11]] : Array (Array (Fin 26)))[s.val]!

def r11ExternalBank (s : Fin 11) : Array (Fin 26) :=
  (#[#[0,1,2,3,4,5,6,7,8,9,10,25],#[0,1,2,3,4,5,6,7,8,9,10,25],#[0,1,2,3,4,5,6,7,8,9,10,25],#[0,1,2,3,4,5,6,7,8,9,10,25],#[0,1,2,3,4,5,6,7,8,9,10,25],#[0,1,2,3,4,5,6,7,8,9,10,25],#[0,1,2,3,4,5,6,7,8,9,10,25],#[0,1,2,3,4,5,6,7,8,9,10,25],#[0,1,2,3,4,5,6,7,8,9,10,25],#[0,1,2,3,4,5,6],#[0,1,2,3,4,5,6]] : Array (Array (Fin 26)))[s.val]!

def r11ReservedBank (s : Fin 11) : Array (Fin 26) :=
  (#[#[],#[],#[],#[],#[],#[],#[],#[],#[],#[12,13,14,15,16,17,18,19,20,21,22,23,24,25],#[12,13,14,15,16,17,18,19,20,21,22,23,24,25]] : Array (Array (Fin 26)))[s.val]!


abbrev R11NestedBank (s : Fin 11) :=
  (Fin (r11DonorUnitBank s).size ⊕ Fin (r11DonorSurvivorBank s).size) ⊕
    (Fin (r11ExternalBank s).size ⊕ Fin (r11ReservedBank s).size)

def r11BankToReceipt (s : Fin 11) : R11NestedBank s → Fin 26 :=
  Sum.elim (Sum.elim (fun i => (r11DonorUnitBank s)[i.val])
                    (fun i => (r11DonorSurvivorBank s)[i.val]))
           (Sum.elim (fun i => (r11ExternalBank s)[i.val])
                    (fun i => (r11ReservedBank s)[i.val]))

set_option maxHeartbeats 3000000 in
theorem r11BankBijective (s : Fin 11) : Function.Bijective (r11BankToReceipt s) := by
  unfold Function.Bijective Function.Injective Function.Surjective
  fin_cases s <;> decide +kernel

noncomputable def r11NestedBankEquiv (s : Fin 11) : R11NestedBank s ≃ Fin 26 :=
  Equiv.ofBijective (r11BankToReceipt s) (r11BankBijective s)

/-- A banked rank chart may use this exact order (rather than a new chart).
The direction of the equivalence is bank to physical receipt. -/
def r11BankThird (s : Fin 11) (j : R11NestedBank s) : Fin 593 :=
  r11NestedThird s (r11BankToReceipt s j)

def r11BankMiddle (s : Fin 11) (j : R11NestedBank s) : Option ℕ :=
  r11ReceiptMiddleLiteral s (r11BankToReceipt s j)

#print axioms r11BankBijective
#print axioms r11NestedBankEquiv
end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169

theorem r11_bank_sizes (j : Fin 11) :
    let X := r11EmbeddingData j
    X.units.length = (r11DonorUnitBank j).size ∧
    X.survivors.length = (r11DonorSurvivorBank j).size ∧
    X.outside.length = (r11ExternalBank j).size ∧
    X.reserved.length = (r11ReservedBank j).size := by
  fin_cases j <;> decide +kernel

abbrev R11ActualBank (j : Fin 11) :=
  let X := r11EmbeddingData j
  (Fin X.units.length ⊕ Fin X.survivors.length) ⊕
    (Fin X.outside.length ⊕ Fin X.reserved.length)

def r11ActualBankTransport (j : Fin 11) : R11ActualBank j ≃ R11NestedBank j :=
  let h := r11_bank_sizes j
  Equiv.sumCongr (Equiv.sumCongr (finCongr h.1) (finCongr h.2.1))
    (Equiv.sumCongr (finCongr h.2.2.1) (finCongr h.2.2.2))

noncomputable def r11ActualBankEquiv (j : Fin 11) : R11ActualBank j ≃ Fin 26 :=
  (r11ActualBankTransport j).trans (r11NestedBankEquiv j)

#print axioms r11ActualBankEquiv
end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169

/-- Raw middle readback, distinct from the surviving combination coordinate
whose actual middle is expanded by the donor frame. -/
def r11BankActualMiddle (s : Fin 11) : R11ActualBank s → Option ℕ :=
  let X := r11EmbeddingData s
  Sum.elim
    (Sum.elim (fun i : Fin X.units.length => some (X.base+X.units[i.val]))
              (fun _ : Fin X.survivors.length => none))
    (Sum.elim (fun i : Fin X.outside.length => some X.outside[i.val])
              (fun i : Fin X.reserved.length => some (X.succBase+X.reserved[i.val])))

theorem r11BankBind (s : Fin 11) : ∀ j : R11ActualBank s,
    r11BankActualMiddle s j =
      r11ReceiptMiddleLiteral s (r11BankToReceipt s (r11ActualBankTransport s j)) := by
  fin_cases s <;> decide +kernel

theorem r11BankBind_equiv (s : Fin 11) (j : R11ActualBank s) :
    r11BankActualMiddle s j = r11ReceiptMiddleLiteral s (r11ActualBankEquiv s j) :=
  r11BankBind s j

#print axioms r11BankBind_equiv
end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split172
noncomputable section

abbrev R11FrozenReceiverFrame := Fin 40 ⊕ Fin 26 ≃ Fin 66
abbrev R11FrozenSuccessorFrame (j : Fin 11) :=
  let X := r11EmbeddingData j
  Fin X.s ⊕ Fin (66-X.s) ≃ Fin 66
abbrev R11FrozenDonorFrame (j : Fin 11) :=
  let X := r11EmbeddingData j
  Fin (66-X.s) ⊕ Fin 13 ≃ Fin X.m

def r11NestedLiteral (j : Fin 11) (S : R11FrozenSuccessorFrame j)
    (D : R11FrozenReceiverFrame) (E : R11FrozenDonorFrame j) :
    Matrix (Fin 26) (Fin 26) (MvPolynomial (RawVar 593 66) ℂ) :=
  let X := r11EmbeddingData j
  let h := r11_embedding_ok j
  frozenNestedMatrix (r11FrozenLabels X h) S D E (r11UnitsEmb X h)
    (r11SurvivesEmb X h) X.cutoff (r11ActualBankEquiv j)

theorem r11_nested_literal_local (j : Fin 11) (S : R11FrozenSuccessorFrame j)
    (D : R11FrozenReceiverFrame) (E : R11FrozenDonorFrame j)
    (hSD : ∀ u v, outPart S u≠outPart D v) :
    ∃ p : RawVar 593 66 → ℂ, (r11NestedLiteral j S D E).map (eval p)=1 := by
  let X := r11EmbeddingData j
  let h := r11_embedding_ok j
  obtain ⟨p, hp, _, _⟩ := frozen_nested_vandermonde_local
    (r11FrozenLabels X h) S D E (r11UnitsEmb X h) (r11SurvivesEmb X h) X.cutoff
    (r11ActualBankEquiv j) hSD h.m_eq h.cutoff_lo h.cutoff_hi (r11_units_cutoff X h)
  exact ⟨p,hp⟩

/-- The two successor charts are frozen by width before any evaluation. -/
theorem r11SuccessorSize (j : Fin 11) : (r11EmbeddingData j).s≤66 := by
  fin_cases j <;> decide +kernel

def r11SuccessorAtWidth (D : R11FrozenReceiverFrame) (n : ℕ)
    (hn : n≤66) (hcap : 66-n≤40) : Fin n ⊕ Fin (66-n) ≃ Fin 66 :=
  Classical.choose (choose_fixed_successor_frame (b:=66) (s:=n) (t:=40)
    D (Nat.add_sub_of_le hn) hcap)

def r11FixedS (D : R11FrozenReceiverFrame) (j : Fin 11) : R11FrozenSuccessorFrame j :=
  r11SuccessorAtWidth D (r11EmbeddingData j).s (r11SuccessorSize j) (r11_embedding_ok j).width

theorem r11_fixed_disj (D : R11FrozenReceiverFrame) (j : Fin 11)
    (u : Fin (66-(r11EmbeddingData j).s)) (v : Fin 26) :
    outPart (r11FixedS D j) u≠outPart D v :=
  Classical.choose_spec (choose_fixed_successor_frame (b:=66) (s:=(r11EmbeddingData j).s)
    (t:=40) D (Nat.add_sub_of_le (r11SuccessorSize j)) (r11_embedding_ok j).width) u v

theorem r11_chart_shape (j : Fin 11) :
    let X := r11EmbeddingData j
    if X.base=316 then X.m=39 ∧ X.s=40 else X.m=40 ∧ X.s=39 := by
  fin_cases j <;> decide +kernel

def r11FixedE (E8 : Fin 26 ⊕ Fin 13 ≃ Fin 39) (E9 : Fin 27 ⊕ Fin 13 ≃ Fin 40)
    (j : Fin 11) : R11FrozenDonorFrame j :=
  if h : (r11EmbeddingData j).base=316 then
    let h' := if_pos h ▸ r11_chart_shape j
    (by change Fin (66-(r11EmbeddingData j).s) ⊕ Fin 13 ≃ Fin (r11EmbeddingData j).m; rw [h'.1,h'.2]; exact E8)
  else
    let h' := if_neg h ▸ r11_chart_shape j
    (by change Fin (66-(r11EmbeddingData j).s) ⊕ Fin 13 ≃ Fin (r11EmbeddingData j).m; rw [h'.1,h'.2]; exact E9)

#print axioms r11FixedE
#print axioms r11_fixed_disj

#print axioms r11_nested_literal_local
end
end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split159.Pilot RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split172
noncomputable section

def r11BankRawEval (s : Fin 11) (S : R11FrozenSuccessorFrame s)
    (E : R11FrozenDonorFrame s) (x : Params→ℂ) (j : R11ActualBank s) : Coords 66 :=
  let X := r11EmbeddingData s
  let h := r11_embedding_ok s
  fun k => eval x (nestedRow (r11FrozenLabels X h) S E
    (r11UnitsEmb X h) (r11SurvivesEmb X h) X.cutoff j k)

private theorem r11_receiver_labels (s : Fin 11) :
    (r11FrozenLabels (r11EmbeddingData s) (r11_embedding_ok s)).receiver=lab roster 11 := by
  apply Function.Embedding.ext
  intro i
  exact Fin.ext ((roster_number 11 i).symm)

/-- Rank witness columns are evaluated at the actual shared middle tuple, using
the exact receipt column order, without reusing the local witness coordinates. -/
theorem r11_nested_middle_projected (s : Fin 11) (S : R11FrozenSuccessorFrame s)
    (D : R11FrozenReceiverFrame) (E : R11FrozenDonorFrame s) (x : Params→ℂ) (j : Fin 26) :
    vecMul (r11BankRawEval s S E x ((r11ActualBankEquiv s).symm j))
      (literalHeadQuotient (s:=40) (b:=66) D (labels (midRaw x) (lab roster 11))) =
      ((r11NestedLiteral s S D E).map (eval x)).col j := by
  have h := frozen_nested_column
    (r11FrozenLabels (r11EmbeddingData s) (r11_embedding_ok s)) S D E
    (r11UnitsEmb (r11EmbeddingData s) (r11_embedding_ok s))
    (r11SurvivesEmb (r11EmbeddingData s) (r11_embedding_ok s))
    (r11EmbeddingData s).cutoff (r11ActualBankEquiv s) x j
  dsimp only at h
  rw [r11_receiver_labels] at h
  exact h

#print axioms r11_nested_middle_projected
end
end RectangularH3.SmallWide.Split169
