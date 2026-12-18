import Mathlib.Tactic.FinCases
import Mathlib.Logic.Equiv.Fin.Basic
import SplitFrozenNestedVandermonde172
import SplitFullChart165


namespace RectangularH3.SmallWide.Split169

def r13NestedSlots (s : Fin 10) : Fin 39 := (#[10,11,12,13,14,15,16,17,18,19] : Array (Fin 39))[s.val]!

def r13ReceiptMiddleLiteral (s : Fin 10) : Fin 26 → Option ℕ :=
  fun j => ((#[#[some 110,some 111,some 112,some 113,some 114,some 115,some 116,some 117,some 118,some 119,some 120,some 448,none,none,none,none,none,none,none,none,none,none,none,none,none,some 425],#[some 121,some 122,some 123,some 124,some 125,some 126,some 127,some 128,some 129,some 130,some 131,some 449,some 448,none,none,none,none,none,none,none,none,none,none,none,none,some 426],#[some 132,some 133,some 134,some 135,some 136,some 137,some 138,some 139,some 140,some 141,some 142,some 450,some 448,some 449,none,none,none,none,none,none,none,none,none,none,none,some 427],#[some 143,some 144,some 145,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 153,some 451,some 448,some 449,some 450,none,none,none,none,none,none,none,none,none,none,some 428],#[some 154,some 155,some 156,some 157,some 158,some 159,some 160,some 161,some 162,some 163,some 164,some 452,some 448,some 449,some 450,some 451,none,none,none,none,none,none,none,none,none,some 429],#[some 165,some 166,some 167,some 168,some 169,some 170,some 171,some 172,some 173,some 174,some 175,some 453,some 448,some 449,some 450,some 451,some 452,none,none,none,none,none,none,none,none,some 430],#[some 176,some 177,some 178,some 179,some 180,some 181,some 182,some 183,some 184,some 185,some 186,some 454,some 448,some 449,some 450,some 451,some 452,some 453,none,none,none,none,none,none,none,some 431],#[some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 455,some 448,some 449,some 450,some 451,some 452,some 453,some 454,none,none,none,none,none,none,some 432],#[some 198,some 199,some 200,some 201,some 202,some 203,some 204,some 205,some 206,some 207,some 208,some 456,some 448,some 449,some 450,some 451,some 452,some 453,some 454,some 455,none,none,none,none,none,some 433],#[some 209,some 210,some 211,some 212,some 213,some 214,some 215,some 216,some 217,some 218,some 219,some 220,some 458,some 448,some 449,some 450,some 451,some 452,some 453,some 454,some 455,some 456,none,none,none,some 414]] : Array (Array (Option ℕ)))[s.val]!)[j.val]!

def r13NestedThird (s : Fin 10) : Fin 26 → Fin 593 :=
  fun j => ((#[#[110,111,112,113,114,115,116,117,118,119,120,448,448,448,448,448,448,448,448,448,448,448,448,448,448,425],#[121,122,123,124,125,126,127,128,129,130,131,449,449,449,449,449,449,449,449,449,449,449,449,449,449,426],#[132,133,134,135,136,137,138,139,140,141,142,450,450,450,450,450,450,450,450,450,450,450,450,450,450,427],#[143,144,145,146,147,148,149,150,151,152,153,451,451,451,451,451,451,451,451,451,451,451,451,451,451,428],#[154,155,156,157,158,159,160,161,162,163,164,452,452,452,452,452,452,452,452,452,452,452,452,452,452,429],#[165,166,167,168,169,170,171,172,173,174,175,453,453,453,453,453,453,453,453,453,453,453,453,453,453,430],#[176,177,178,179,180,181,182,183,184,185,186,454,454,454,454,454,454,454,454,454,454,454,454,454,454,431],#[187,188,189,190,191,192,193,194,195,196,197,455,455,455,455,455,455,455,455,455,455,455,455,455,455,432],#[198,199,200,201,202,203,204,205,206,207,208,456,456,456,456,456,456,456,456,456,456,456,456,456,456,433],#[209,210,211,212,213,214,215,216,217,218,219,220,458,458,458,458,458,458,458,458,458,458,458,458,458,414]] : Array (Array (Fin 593)))[s.val]!)[j.val]!

end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169

structure R13EmbeddingData where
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

def r13EmbeddingData : Fin 10 → R13EmbeddingData
  | 0 => ⟨40,39,434,474,14,[14],[0,1,2,3,4,5,6,7,8,9,10,11,12],[110,111,112,113,114,115,116,117,118,119,120,425],[]⟩
  | 1 => ⟨40,39,434,474,14,[14,15],[1,2,3,4,5,6,7,8,9,10,11,12],[121,122,123,124,125,126,127,128,129,130,131,426],[]⟩
  | 2 => ⟨40,39,434,474,14,[14,15,16],[2,3,4,5,6,7,8,9,10,11,12],[132,133,134,135,136,137,138,139,140,141,142,427],[]⟩
  | 3 => ⟨40,39,434,474,14,[14,15,16,17],[3,4,5,6,7,8,9,10,11,12],[143,144,145,146,147,148,149,150,151,152,153,428],[]⟩
  | 4 => ⟨40,39,434,474,14,[14,15,16,17,18],[4,5,6,7,8,9,10,11,12],[154,155,156,157,158,159,160,161,162,163,164,429],[]⟩
  | 5 => ⟨40,39,434,474,14,[14,15,16,17,18,19],[5,6,7,8,9,10,11,12],[165,166,167,168,169,170,171,172,173,174,175,430],[]⟩
  | 6 => ⟨40,39,434,474,14,[14,15,16,17,18,19,20],[6,7,8,9,10,11,12],[176,177,178,179,180,181,182,183,184,185,186,431],[]⟩
  | 7 => ⟨40,39,434,474,14,[14,15,16,17,18,19,20,21],[7,8,9,10,11,12],[187,188,189,190,191,192,193,194,195,196,197,432],[]⟩
  | 8 => ⟨40,39,434,474,14,[14,15,16,17,18,19,20,21,22],[8,9,10,11,12],[198,199,200,201,202,203,204,205,206,207,208,433],[]⟩
  | 9 => ⟨40,39,434,474,14,[14,15,16,17,18,19,20,21,22,24],[10,11,12],[209,210,211,212,213,214,215,216,217,218,219,220,414],[]⟩
  | _ => default


/-- Ledger constraints checked once per actual seat, not pairwise across the large label set. -/
structure R13EmbeddingOK (X : R13EmbeddingData) : Prop where
  m_eq : (66-X.s)+13=X.m
  width : 66-X.s ≤ 40
  cutoff_lo : 13 ≤ X.cutoff
  cutoff_hi : X.cutoff ≤ X.m
  bank_sum : (X.units.length+X.survivors.length)+(X.outside.length+X.reserved.length)=26
  phys_bounds : X.base+X.m ≤ 593 ∧ X.succBase+X.s ≤ 593
  intervals :
    (X.base+X.m ≤ X.succBase ∨ X.succBase+X.s ≤ X.base) ∧
    (X.base+X.m ≤ 513 ∨ 553 ≤ X.base) ∧
    (X.succBase+X.s ≤ 513 ∨ 553 ≤ X.succBase)
  units_nd : X.units.Nodup
  survives_nd : X.survivors.Nodup
  outside_nd : X.outside.Nodup
  reserved_nd : X.reserved.Nodup
  units_ok : X.units.all (fun j => (X.cutoff≤j) && (j<X.m))=true
  survives_ok : X.survivors.all (fun j => j<13)=true
  outside_ok : X.outside.all (fun j => (j<593) &&
    ((j<X.base)||(X.base+X.m≤j)) &&
    ((j<X.succBase)||(X.succBase+X.s≤j)) &&
    ((j<513)||(553≤j)))=true
  reserved_ok : X.reserved.all (fun j => j<X.s)=true

set_option maxHeartbeats 3000000 in
theorem r13_embedding_ok (j : Fin 10) : R13EmbeddingOK (r13EmbeddingData j) := by
  fin_cases j <;> constructor <;> decide +kernel

private theorem get_mem_exact13 (L : List ℕ) (j : Fin L.length) : L[j.val] ∈ L :=
  List.getElem_mem j.isLt

def embedList13 (L : List ℕ) (n : ℕ) (hnd : L.Nodup)
    (h : ∀ j ∈ L, j<n) : Fin L.length ↪ Fin n where
  toFun j := ⟨L[j.val],h _ (get_mem_exact13 L j)⟩
  inj' := fun i j he => Fin.ext ((List.getElem_inj hnd).mp (congrArg Fin.val he))

theorem get_units_bounds13 (X : R13EmbeddingData) (h : R13EmbeddingOK X)
    (j : ℕ) (hj : j∈X.units) : X.cutoff≤j ∧ j<X.m := by
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using List.all_eq_true.mp h.units_ok j hj

theorem get_outside_bounds13 (X : R13EmbeddingData) (h : R13EmbeddingOK X)
    (j : ℕ) (hj : j∈X.outside) :
    ((j<593 ∧ (j<X.base ∨ X.base+X.m≤j)) ∧
      (j<X.succBase ∨ X.succBase+X.s≤j)) ∧
      (j<513 ∨ 553≤j) := by
  simpa only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] using List.all_eq_true.mp h.outside_ok j hj

def r13UnitsEmb (X : R13EmbeddingData) (h : R13EmbeddingOK X) : Fin X.units.length ↪ Fin X.m :=
  embedList13 X.units X.m h.units_nd fun j hj => (get_units_bounds13 X h j hj).2

theorem r13_units_cutoff (X : R13EmbeddingData) (h : R13EmbeddingOK X) (j : Fin X.units.length) :
    X.cutoff≤(r13UnitsEmb X h j).val :=
  (get_units_bounds13 X h _ (get_mem_exact13 X.units j)).1

def r13SurvivesEmb (X : R13EmbeddingData) (h : R13EmbeddingOK X) :
    Fin X.survivors.length ↪ Fin 13 :=
  embedList13 X.survivors 13 h.survives_nd fun j hj => by
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp h.survives_ok j hj

def r13ReservedEmb (X : R13EmbeddingData) (h : R13EmbeddingOK X) :
    Fin X.reserved.length ↪ Fin X.s :=
  embedList13 X.reserved X.s h.reserved_nd fun j hj => by
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp h.reserved_ok j hj

def r13OutsideEmb (X : R13EmbeddingData) (h : R13EmbeddingOK X) :
    Fin X.outside.length ↪ Fin 593 :=
  embedList13 X.outside 593 h.outside_nd fun j hj => (get_outside_bounds13 X h j hj).1.1.1

#print axioms r13_embedding_ok
#print axioms r13UnitsEmb
end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169

private def offset593 {n : ℕ} (a : ℕ) (h : a+n≤593) : Fin n ↪ Fin 593 where
  toFun j := ⟨a+j.val, by have := j.isLt; omega⟩
  inj' := by
    intro i j e
    exact Fin.ext (by have e' := congrArg Fin.val e; change a+i.val=a+j.val at e'; omega)

private theorem offset593_val {n : ℕ} (a : ℕ) (h : a+n≤593) (j : Fin n) :
    (offset593 a h j).val=a+j.val := rfl

theorem r13OutsideMembership (X : R13EmbeddingData) (h : R13EmbeddingOK X) (j : Fin X.outside.length) :
    (r13OutsideEmb X h j).val∈X.outside := List.getElem_mem j.isLt

def r13FrozenLabels (X : R13EmbeddingData) (h : R13EmbeddingOK X) :
    RectangularH3.SmallWide.Split172.Labels 593 X.m X.s 40 X.outside.length X.reserved.length where
  donor := offset593 X.base h.phys_bounds.1
  successor := offset593 X.succBase h.phys_bounds.2
  receiver := offset593 513 (by decide)
  ordinary := r13OutsideEmb X h
  reserved := r13ReservedEmb X h
  distinct := by
    rintro (i|(i|(i|i))) (j|(j|(j|j))) e
    all_goals simp only [Sum.elim_inl,Sum.elim_inr] at e
    all_goals have z := congrArg Fin.val e
    all_goals try simp only [offset593_val] at z
    all_goals have hi := i.isLt; have hj := j.isLt
    all_goals obtain ⟨a,b,c⟩ := h.intervals
    all_goals try have oi := get_outside_bounds13 X h _ (r13OutsideMembership X h i)
    all_goals try have oj := get_outside_bounds13 X h _ (r13OutsideMembership X h j)
    all_goals try simp only [Sum.inl.injEq,Sum.inr.injEq]
    all_goals
      first
      | exact Fin.ext (by omega)
      | exact (r13OutsideEmb X h).injective e
      | exfalso; omega

#print axioms r13FrozenLabels
end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169

def r13DonorUnitBank (s : Fin 10) : Array (Fin 26) :=
  (#[#[11],#[12,11],#[12,13,11],#[12,13,14,11],#[12,13,14,15,11],#[12,13,14,15,16,11],#[12,13,14,15,16,17,11],#[12,13,14,15,16,17,18,11],#[12,13,14,15,16,17,18,19,11],#[13,14,15,16,17,18,19,20,21,12]] : Array (Array (Fin 26)))[s.val]!

def r13DonorSurvivorBank (s : Fin 10) : Array (Fin 26) :=
  (#[#[12,13,14,15,16,17,18,19,20,21,22,23,24],#[13,14,15,16,17,18,19,20,21,22,23,24],#[14,15,16,17,18,19,20,21,22,23,24],#[15,16,17,18,19,20,21,22,23,24],#[16,17,18,19,20,21,22,23,24],#[17,18,19,20,21,22,23,24],#[18,19,20,21,22,23,24],#[19,20,21,22,23,24],#[20,21,22,23,24],#[22,23,24]] : Array (Array (Fin 26)))[s.val]!

def r13ExternalBank (s : Fin 10) : Array (Fin 26) :=
  (#[#[0,1,2,3,4,5,6,7,8,9,10,25],#[0,1,2,3,4,5,6,7,8,9,10,25],#[0,1,2,3,4,5,6,7,8,9,10,25],#[0,1,2,3,4,5,6,7,8,9,10,25],#[0,1,2,3,4,5,6,7,8,9,10,25],#[0,1,2,3,4,5,6,7,8,9,10,25],#[0,1,2,3,4,5,6,7,8,9,10,25],#[0,1,2,3,4,5,6,7,8,9,10,25],#[0,1,2,3,4,5,6,7,8,9,10,25],#[0,1,2,3,4,5,6,7,8,9,10,11,25]] : Array (Array (Fin 26)))[s.val]!

def r13ReservedBank (s : Fin 10) : Array (Fin 26) :=
  (#[#[],#[],#[],#[],#[],#[],#[],#[],#[],#[]] : Array (Array (Fin 26)))[s.val]!


abbrev R13NestedBank (s : Fin 10) :=
  (Fin (r13DonorUnitBank s).size ⊕ Fin (r13DonorSurvivorBank s).size) ⊕
    (Fin (r13ExternalBank s).size ⊕ Fin (r13ReservedBank s).size)

def r13BankToReceipt (s : Fin 10) : R13NestedBank s → Fin 26 :=
  Sum.elim (Sum.elim (fun i => (r13DonorUnitBank s)[i.val])
                    (fun i => (r13DonorSurvivorBank s)[i.val]))
           (Sum.elim (fun i => (r13ExternalBank s)[i.val])
                    (fun i => (r13ReservedBank s)[i.val]))

set_option maxHeartbeats 3000000 in
theorem r13BankBijective (s : Fin 10) : Function.Bijective (r13BankToReceipt s) := by
  unfold Function.Bijective Function.Injective Function.Surjective
  fin_cases s <;> decide +kernel

noncomputable def r13NestedBankEquiv (s : Fin 10) : R13NestedBank s ≃ Fin 26 :=
  Equiv.ofBijective (r13BankToReceipt s) (r13BankBijective s)

/-- A banked rank chart may use this exact order (rather than a new chart).
The direction of the equivalence is bank to physical receipt. -/
def r13BankThird (s : Fin 10) (j : R13NestedBank s) : Fin 593 :=
  r13NestedThird s (r13BankToReceipt s j)

def r13BankMiddle (s : Fin 10) (j : R13NestedBank s) : Option ℕ :=
  r13ReceiptMiddleLiteral s (r13BankToReceipt s j)

#print axioms r13BankBijective
#print axioms r13NestedBankEquiv
end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169

theorem r13_bank_sizes (j : Fin 10) :
    let X := r13EmbeddingData j
    X.units.length = (r13DonorUnitBank j).size ∧
    X.survivors.length = (r13DonorSurvivorBank j).size ∧
    X.outside.length = (r13ExternalBank j).size ∧
    X.reserved.length = (r13ReservedBank j).size := by
  fin_cases j <;> decide +kernel

abbrev R13ActualBank (j : Fin 10) :=
  let X := r13EmbeddingData j
  (Fin X.units.length ⊕ Fin X.survivors.length) ⊕
    (Fin X.outside.length ⊕ Fin X.reserved.length)

def r13ActualBankTransport (j : Fin 10) : R13ActualBank j ≃ R13NestedBank j :=
  let h := r13_bank_sizes j
  Equiv.sumCongr (Equiv.sumCongr (finCongr h.1) (finCongr h.2.1))
    (Equiv.sumCongr (finCongr h.2.2.1) (finCongr h.2.2.2))

noncomputable def r13ActualBankEquiv (j : Fin 10) : R13ActualBank j ≃ Fin 26 :=
  (r13ActualBankTransport j).trans (r13NestedBankEquiv j)

#print axioms r13ActualBankEquiv
end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169

/-- Raw middle readback, distinct from the surviving combination coordinate
whose actual middle is expanded by the donor frame. -/
def r13BankActualMiddle (s : Fin 10) : R13ActualBank s → Option ℕ :=
  let X := r13EmbeddingData s
  Sum.elim
    (Sum.elim (fun i : Fin X.units.length => some (X.base+X.units[i.val]))
              (fun _ : Fin X.survivors.length => none))
    (Sum.elim (fun i : Fin X.outside.length => some X.outside[i.val])
              (fun i : Fin X.reserved.length => some (X.succBase+X.reserved[i.val])))

theorem r13BankBind (s : Fin 10) : ∀ j : R13ActualBank s,
    r13BankActualMiddle s j =
      r13ReceiptMiddleLiteral s (r13BankToReceipt s (r13ActualBankTransport s j)) := by
  fin_cases s <;> decide +kernel

theorem r13BankBind_equiv (s : Fin 10) (j : R13ActualBank s) :
    r13BankActualMiddle s j = r13ReceiptMiddleLiteral s (r13ActualBankEquiv s j) :=
  r13BankBind s j

#print axioms r13BankBind_equiv
end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split172
noncomputable section

abbrev R13FrozenReceiverFrame := Fin 40 ⊕ Fin 26 ≃ Fin 66
abbrev R13FrozenSuccessorFrame (j : Fin 10) :=
  let X := r13EmbeddingData j
  Fin X.s ⊕ Fin (66-X.s) ≃ Fin 66
abbrev R13FrozenDonorFrame (j : Fin 10) :=
  let X := r13EmbeddingData j
  Fin (66-X.s) ⊕ Fin 13 ≃ Fin X.m

def r13NestedLiteral (j : Fin 10) (S : R13FrozenSuccessorFrame j)
    (D : R13FrozenReceiverFrame) (E : R13FrozenDonorFrame j) :
    Matrix (Fin 26) (Fin 26) (MvPolynomial (RawVar 593 66) ℂ) :=
  let X := r13EmbeddingData j
  let h := r13_embedding_ok j
  frozenNestedMatrix (r13FrozenLabels X h) S D E (r13UnitsEmb X h)
    (r13SurvivesEmb X h) X.cutoff (r13ActualBankEquiv j)

theorem r13_nested_literal_local (j : Fin 10) (S : R13FrozenSuccessorFrame j)
    (D : R13FrozenReceiverFrame) (E : R13FrozenDonorFrame j)
    (hSD : ∀ u v, outPart S u≠outPart D v) :
    ∃ p : RawVar 593 66 → ℂ, (r13NestedLiteral j S D E).map (eval p)=1 := by
  let X := r13EmbeddingData j
  let h := r13_embedding_ok j
  obtain ⟨p, hp, _, _⟩ := frozen_nested_vandermonde_local
    (r13FrozenLabels X h) S D E (r13UnitsEmb X h) (r13SurvivesEmb X h) X.cutoff
    (r13ActualBankEquiv j) hSD h.m_eq h.cutoff_lo h.cutoff_hi (r13_units_cutoff X h)
  exact ⟨p,hp⟩

/-- The two successor charts are frozen by width before any evaluation. -/
theorem r13SuccessorSize (j : Fin 10) : (r13EmbeddingData j).s≤66 := by
  fin_cases j <;> decide +kernel

def r13SuccessorAtWidth (D : R13FrozenReceiverFrame) (n : ℕ)
    (hn : n≤66) (hcap : 66-n≤40) : Fin n ⊕ Fin (66-n) ≃ Fin 66 :=
  Classical.choose (choose_fixed_successor_frame (b:=66) (s:=n) (t:=40)
    D (Nat.add_sub_of_le hn) hcap)

def r13FixedS (D : R13FrozenReceiverFrame) (j : Fin 10) : R13FrozenSuccessorFrame j :=
  r13SuccessorAtWidth D (r13EmbeddingData j).s (r13SuccessorSize j) (r13_embedding_ok j).width

theorem r13_fixed_disj (D : R13FrozenReceiverFrame) (j : Fin 10)
    (u : Fin (66-(r13EmbeddingData j).s)) (v : Fin 26) :
    outPart (r13FixedS D j) u≠outPart D v :=
  Classical.choose_spec (choose_fixed_successor_frame (b:=66) (s:=(r13EmbeddingData j).s)
    (t:=40) D (Nat.add_sub_of_le (r13SuccessorSize j)) (r13_embedding_ok j).width) u v

theorem r13_chart_shape (j : Fin 10) :
    let X := r13EmbeddingData j
    X.m=40 ∧ X.s=39 := by
  fin_cases j <;> decide +kernel

def r13FixedE (E11 : Fin 27 ⊕ Fin 13 ≃ Fin 40)
    (j : Fin 10) : R13FrozenDonorFrame j := by
  have h := r13_chart_shape j
  change Fin (66-(r13EmbeddingData j).s) ⊕ Fin 13 ≃ Fin (r13EmbeddingData j).m
  rw [h.1,h.2]
  exact E11

#print axioms r13FixedE
#print axioms r13_fixed_disj

#print axioms r13_nested_literal_local
end
end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split159.Pilot RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split172
noncomputable section

def r13BankRawEval (s : Fin 10) (S : R13FrozenSuccessorFrame s)
    (E : R13FrozenDonorFrame s) (x : Params→ℂ) (j : R13ActualBank s) : Coords 66 :=
  let X := r13EmbeddingData s
  let h := r13_embedding_ok s
  fun k => eval x (nestedRow (r13FrozenLabels X h) S E
    (r13UnitsEmb X h) (r13SurvivesEmb X h) X.cutoff j k)

private theorem r13_receiver_labels (s : Fin 10) :
    (r13FrozenLabels (r13EmbeddingData s) (r13_embedding_ok s)).receiver=lab roster 13 := by
  apply Function.Embedding.ext
  intro i
  exact Fin.ext ((roster_number 13 i).symm)

/-- Rank witness columns are evaluated at the actual shared middle tuple, using
the exact receipt column order, without reusing the local witness coordinates. -/
theorem r13_nested_middle_projected (s : Fin 10) (S : R13FrozenSuccessorFrame s)
    (D : R13FrozenReceiverFrame) (E : R13FrozenDonorFrame s) (x : Params→ℂ) (j : Fin 26) :
    vecMul (r13BankRawEval s S E x ((r13ActualBankEquiv s).symm j))
      (literalHeadQuotient (s:=40) (b:=66) D (labels (midRaw x) (lab roster 13))) =
      ((r13NestedLiteral s S D E).map (eval x)).col j := by
  have h := frozen_nested_column
    (r13FrozenLabels (r13EmbeddingData s) (r13_embedding_ok s)) S D E
    (r13UnitsEmb (r13EmbeddingData s) (r13_embedding_ok s))
    (r13SurvivesEmb (r13EmbeddingData s) (r13_embedding_ok s))
    (r13EmbeddingData s).cutoff (r13ActualBankEquiv s) x j
  dsimp only at h
  rw [r13_receiver_labels] at h
  exact h

#print axioms r13_nested_middle_projected
end
end RectangularH3.SmallWide.Split169
