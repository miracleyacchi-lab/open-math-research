import Mathlib.Tactic.FinCases
import Mathlib.Logic.Equiv.Fin.Basic
import SplitFrozenNestedVandermonde172
import SplitFullChart165


namespace RectangularH3.SmallWide.Split169

def r14NestedSlots (s : Fin 10) : Fin 38 := (#[8,9,10,11,12,13,14,15,25,30] : Array (Fin 38))[s.val]!

def r14ReceiptMiddleLiteral (s : Fin 10) : Fin 26 → Option ℕ :=
  fun j => ((#[#[some 93,some 94,some 95,some 96,some 97,some 98,some 99,some 100,some 101,some 102,some 103,some 104,some 488,none,none,none,none,none,none,none,none,none,none,none,none,none],#[some 105,some 106,some 107,some 108,some 109,some 110,some 111,some 112,some 113,some 114,some 115,some 116,some 489,some 488,none,none,none,none,none,none,none,none,none,none,none,none],#[some 117,some 118,some 119,some 120,some 121,some 122,some 123,some 124,some 125,some 126,some 127,some 128,some 490,some 488,some 489,none,none,none,none,none,none,none,none,none,none,none],#[some 129,some 130,some 131,some 132,some 133,some 134,some 135,some 136,some 137,some 138,some 139,some 140,some 491,some 488,some 489,some 490,none,none,none,none,none,none,none,none,none,none],#[some 141,some 142,some 143,some 144,some 145,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 492,some 488,some 489,some 490,some 491,none,none,none,none,none,none,none,none,none],#[some 153,some 154,some 155,some 156,some 157,some 158,some 159,some 160,some 161,some 162,some 163,some 164,some 493,some 488,some 489,some 490,some 491,some 492,none,none,none,none,none,none,none,none],#[some 165,some 166,some 167,some 168,some 169,some 170,some 171,some 172,some 173,some 174,some 175,some 176,some 494,some 488,some 489,some 490,some 491,some 492,some 493,none,none,none,none,none,none,none],#[some 177,some 178,some 179,some 180,some 181,some 182,some 183,some 184,some 185,some 186,some 187,some 188,some 189,some 190,some 498,some 488,some 489,some 490,some 491,some 492,some 493,some 494,none,none,none,some 453],#[some 324,some 325,some 326,some 327,some 328,some 329,some 330,some 457,none,none,none,none,some 511,some 499,some 500,some 501,some 502,some 503,some 504,some 505,some 506,some 507,some 508,some 509,some 510,some 512],#[some 363,some 364,some 365,some 366,some 367,some 368,some 369,some 370,some 459,some 457,none,none,some 510,some 499,some 500,some 501,some 502,some 503,some 504,some 505,some 506,some 507,some 508,some 509,some 511,some 512]] : Array (Array (Option ℕ)))[s.val]!)[j.val]!

def r14NestedThird (s : Fin 10) : Fin 26 → Fin 593 :=
  fun j => ((#[#[93,94,95,96,97,98,99,100,101,102,103,104,488,488,488,488,488,488,488,488,488,488,488,488,488,488],#[105,106,107,108,109,110,111,112,113,114,115,116,489,489,489,489,489,489,489,489,489,489,489,489,489,489],#[117,118,119,120,121,122,123,124,125,126,127,128,490,490,490,490,490,490,490,490,490,490,490,490,490,490],#[129,130,131,132,133,134,135,136,137,138,139,140,491,491,491,491,491,491,491,491,491,491,491,491,491,491],#[141,142,143,144,145,146,147,148,149,150,151,152,492,492,492,492,492,492,492,492,492,492,492,492,492,492],#[153,154,155,156,157,158,159,160,161,162,163,164,493,493,493,493,493,493,493,493,493,493,493,493,493,493],#[165,166,167,168,169,170,171,172,173,174,175,176,494,494,494,494,494,494,494,494,494,494,494,494,494,494],#[177,178,179,180,181,182,183,184,185,186,187,188,189,190,498,498,498,498,498,498,498,498,498,498,498,453],#[324,325,326,327,328,329,330,457,457,457,457,457,511,511,511,511,511,511,511,511,511,511,511,511,511,511],#[363,364,365,366,367,368,369,370,459,459,459,459,510,510,510,510,510,510,510,510,510,510,510,510,510,510]] : Array (Array (Fin 593)))[s.val]!)[j.val]!

end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169

structure R14EmbeddingData where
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

def r14EmbeddingData : Fin 10 → R14EmbeddingData
  | 0 => ⟨39,40,474,513,14,[14],[0,1,2,3,4,5,6,7,8,9,10,11,12],[93,94,95,96,97,98,99,100,101,102,103,104],[]⟩
  | 1 => ⟨39,40,474,513,14,[14,15],[1,2,3,4,5,6,7,8,9,10,11,12],[105,106,107,108,109,110,111,112,113,114,115,116],[]⟩
  | 2 => ⟨39,40,474,513,14,[14,15,16],[2,3,4,5,6,7,8,9,10,11,12],[117,118,119,120,121,122,123,124,125,126,127,128],[]⟩
  | 3 => ⟨39,40,474,513,14,[14,15,16,17],[3,4,5,6,7,8,9,10,11,12],[129,130,131,132,133,134,135,136,137,138,139,140],[]⟩
  | 4 => ⟨39,40,474,513,14,[14,15,16,17,18],[4,5,6,7,8,9,10,11,12],[141,142,143,144,145,146,147,148,149,150,151,152],[]⟩
  | 5 => ⟨39,40,474,513,14,[14,15,16,17,18,19],[5,6,7,8,9,10,11,12],[153,154,155,156,157,158,159,160,161,162,163,164],[]⟩
  | 6 => ⟨39,40,474,513,14,[14,15,16,17,18,19,20],[6,7,8,9,10,11,12],[165,166,167,168,169,170,171,172,173,174,175,176],[]⟩
  | 7 => ⟨39,40,474,513,14,[14,15,16,17,18,19,20,24],[10,11,12],[177,178,179,180,181,182,183,184,185,186,187,188,189,190,453],[]⟩
  | 8 => ⟨40,39,434,474,14,[23],[9,10,11,12],[324,325,326,327,328,329,330],[37,25,26,27,28,29,30,31,32,33,34,35,36,38]⟩
  | 9 => ⟨40,39,434,474,14,[23,25],[11,12],[363,364,365,366,367,368,369,370],[36,25,26,27,28,29,30,31,32,33,34,35,37,38]⟩
  | _ => default


/-- Ledger constraints checked once per actual seat, not pairwise across the large label set. -/
structure R14EmbeddingOK (X : R14EmbeddingData) : Prop where
  m_eq : (66-X.s)+13=X.m
  width : 66-X.s ≤ 40
  cutoff_lo : 13 ≤ X.cutoff
  cutoff_hi : X.cutoff ≤ X.m
  bank_sum : (X.units.length+X.survivors.length)+(X.outside.length+X.reserved.length)=26
  phys_bounds : X.base+X.m ≤ 593 ∧ X.succBase+X.s ≤ 593
  intervals :
    (X.base+X.m ≤ X.succBase ∨ X.succBase+X.s ≤ X.base) ∧
    (X.base+X.m ≤ 553 ∨ 593 ≤ X.base) ∧
    (X.succBase+X.s ≤ 553 ∨ 593 ≤ X.succBase)
  units_nd : X.units.Nodup
  survives_nd : X.survivors.Nodup
  outside_nd : X.outside.Nodup
  reserved_nd : X.reserved.Nodup
  units_ok : X.units.all (fun j => (X.cutoff≤j) && (j<X.m))=true
  survives_ok : X.survivors.all (fun j => j<13)=true
  outside_ok : X.outside.all (fun j => (j<593) &&
    ((j<X.base)||(X.base+X.m≤j)) &&
    ((j<X.succBase)||(X.succBase+X.s≤j)) &&
    ((j<553)||(593≤j)))=true
  reserved_ok : X.reserved.all (fun j => j<X.s)=true

set_option maxHeartbeats 3000000 in
theorem r14_embedding_ok (j : Fin 10) : R14EmbeddingOK (r14EmbeddingData j) := by
  fin_cases j <;> constructor <;> decide +kernel

private theorem get_mem_exact14 (L : List ℕ) (j : Fin L.length) : L[j.val] ∈ L :=
  List.getElem_mem j.isLt

def embedList14 (L : List ℕ) (n : ℕ) (hnd : L.Nodup)
    (h : ∀ j ∈ L, j<n) : Fin L.length ↪ Fin n where
  toFun j := ⟨L[j.val],h _ (get_mem_exact14 L j)⟩
  inj' := fun i j he => Fin.ext ((List.getElem_inj hnd).mp (congrArg Fin.val he))

theorem get_units_bounds14 (X : R14EmbeddingData) (h : R14EmbeddingOK X)
    (j : ℕ) (hj : j∈X.units) : X.cutoff≤j ∧ j<X.m := by
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using List.all_eq_true.mp h.units_ok j hj

theorem get_outside_bounds14 (X : R14EmbeddingData) (h : R14EmbeddingOK X)
    (j : ℕ) (hj : j∈X.outside) :
    ((j<593 ∧ (j<X.base ∨ X.base+X.m≤j)) ∧
      (j<X.succBase ∨ X.succBase+X.s≤j)) ∧
      (j<553 ∨ 593≤j) := by
  simpa only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] using List.all_eq_true.mp h.outside_ok j hj

def r14UnitsEmb (X : R14EmbeddingData) (h : R14EmbeddingOK X) : Fin X.units.length ↪ Fin X.m :=
  embedList14 X.units X.m h.units_nd fun j hj => (get_units_bounds14 X h j hj).2

theorem r14_units_cutoff (X : R14EmbeddingData) (h : R14EmbeddingOK X) (j : Fin X.units.length) :
    X.cutoff≤(r14UnitsEmb X h j).val :=
  (get_units_bounds14 X h _ (get_mem_exact14 X.units j)).1

def r14SurvivesEmb (X : R14EmbeddingData) (h : R14EmbeddingOK X) :
    Fin X.survivors.length ↪ Fin 13 :=
  embedList14 X.survivors 13 h.survives_nd fun j hj => by
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp h.survives_ok j hj

def r14ReservedEmb (X : R14EmbeddingData) (h : R14EmbeddingOK X) :
    Fin X.reserved.length ↪ Fin X.s :=
  embedList14 X.reserved X.s h.reserved_nd fun j hj => by
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp h.reserved_ok j hj

def r14OutsideEmb (X : R14EmbeddingData) (h : R14EmbeddingOK X) :
    Fin X.outside.length ↪ Fin 593 :=
  embedList14 X.outside 593 h.outside_nd fun j hj => (get_outside_bounds14 X h j hj).1.1.1

#print axioms r14_embedding_ok
#print axioms r14UnitsEmb
end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169

private def offset593 {n : ℕ} (a : ℕ) (h : a+n≤593) : Fin n ↪ Fin 593 where
  toFun j := ⟨a+j.val, by have := j.isLt; omega⟩
  inj' := by
    intro i j e
    exact Fin.ext (by have e' := congrArg Fin.val e; change a+i.val=a+j.val at e'; omega)

private theorem offset593_val {n : ℕ} (a : ℕ) (h : a+n≤593) (j : Fin n) :
    (offset593 a h j).val=a+j.val := rfl

theorem r14OutsideMembership (X : R14EmbeddingData) (h : R14EmbeddingOK X) (j : Fin X.outside.length) :
    (r14OutsideEmb X h j).val∈X.outside := List.getElem_mem j.isLt

def r14FrozenLabels (X : R14EmbeddingData) (h : R14EmbeddingOK X) :
    RectangularH3.SmallWide.Split172.Labels 593 X.m X.s 40 X.outside.length X.reserved.length where
  donor := offset593 X.base h.phys_bounds.1
  successor := offset593 X.succBase h.phys_bounds.2
  receiver := offset593 553 (by decide)
  ordinary := r14OutsideEmb X h
  reserved := r14ReservedEmb X h
  distinct := by
    rintro (i|(i|(i|i))) (j|(j|(j|j))) e
    all_goals simp only [Sum.elim_inl,Sum.elim_inr] at e
    all_goals have z := congrArg Fin.val e
    all_goals try simp only [offset593_val] at z
    all_goals have hi := i.isLt; have hj := j.isLt
    all_goals obtain ⟨a,b,c⟩ := h.intervals
    all_goals try have oi := get_outside_bounds14 X h _ (r14OutsideMembership X h i)
    all_goals try have oj := get_outside_bounds14 X h _ (r14OutsideMembership X h j)
    all_goals try simp only [Sum.inl.injEq,Sum.inr.injEq]
    all_goals
      first
      | exact Fin.ext (by omega)
      | exact (r14OutsideEmb X h).injective e
      | exfalso; omega

#print axioms r14FrozenLabels
end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169

def r14DonorUnitBank (s : Fin 10) : Array (Fin 26) :=
  (#[#[12],#[13,12],#[13,14,12],#[13,14,15,12],#[13,14,15,16,12],#[13,14,15,16,17,12],#[13,14,15,16,17,18,12],#[15,16,17,18,19,20,21,14],#[7],#[9,8]] : Array (Array (Fin 26)))[s.val]!

def r14DonorSurvivorBank (s : Fin 10) : Array (Fin 26) :=
  (#[#[13,14,15,16,17,18,19,20,21,22,23,24,25],#[14,15,16,17,18,19,20,21,22,23,24,25],#[15,16,17,18,19,20,21,22,23,24,25],#[16,17,18,19,20,21,22,23,24,25],#[17,18,19,20,21,22,23,24,25],#[18,19,20,21,22,23,24,25],#[19,20,21,22,23,24,25],#[22,23,24],#[8,9,10,11],#[10,11]] : Array (Array (Fin 26)))[s.val]!

def r14ExternalBank (s : Fin 10) : Array (Fin 26) :=
  (#[#[0,1,2,3,4,5,6,7,8,9,10,11],#[0,1,2,3,4,5,6,7,8,9,10,11],#[0,1,2,3,4,5,6,7,8,9,10,11],#[0,1,2,3,4,5,6,7,8,9,10,11],#[0,1,2,3,4,5,6,7,8,9,10,11],#[0,1,2,3,4,5,6,7,8,9,10,11],#[0,1,2,3,4,5,6,7,8,9,10,11],#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,25],#[0,1,2,3,4,5,6],#[0,1,2,3,4,5,6,7]] : Array (Array (Fin 26)))[s.val]!

def r14ReservedBank (s : Fin 10) : Array (Fin 26) :=
  (#[#[],#[],#[],#[],#[],#[],#[],#[],#[12,13,14,15,16,17,18,19,20,21,22,23,24,25],#[12,13,14,15,16,17,18,19,20,21,22,23,24,25]] : Array (Array (Fin 26)))[s.val]!


abbrev R14NestedBank (s : Fin 10) :=
  (Fin (r14DonorUnitBank s).size ⊕ Fin (r14DonorSurvivorBank s).size) ⊕
    (Fin (r14ExternalBank s).size ⊕ Fin (r14ReservedBank s).size)

def r14BankToReceipt (s : Fin 10) : R14NestedBank s → Fin 26 :=
  Sum.elim (Sum.elim (fun i => (r14DonorUnitBank s)[i.val])
                    (fun i => (r14DonorSurvivorBank s)[i.val]))
           (Sum.elim (fun i => (r14ExternalBank s)[i.val])
                    (fun i => (r14ReservedBank s)[i.val]))

set_option maxHeartbeats 3000000 in
theorem r14BankBijective (s : Fin 10) : Function.Bijective (r14BankToReceipt s) := by
  unfold Function.Bijective Function.Injective Function.Surjective
  fin_cases s <;> decide +kernel

noncomputable def r14NestedBankEquiv (s : Fin 10) : R14NestedBank s ≃ Fin 26 :=
  Equiv.ofBijective (r14BankToReceipt s) (r14BankBijective s)

/-- A banked rank chart may use this exact order (rather than a new chart).
The direction of the equivalence is bank to physical receipt. -/
def r14BankThird (s : Fin 10) (j : R14NestedBank s) : Fin 593 :=
  r14NestedThird s (r14BankToReceipt s j)

def r14BankMiddle (s : Fin 10) (j : R14NestedBank s) : Option ℕ :=
  r14ReceiptMiddleLiteral s (r14BankToReceipt s j)

#print axioms r14BankBijective
#print axioms r14NestedBankEquiv
end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169

theorem r14_bank_sizes (j : Fin 10) :
    let X := r14EmbeddingData j
    X.units.length = (r14DonorUnitBank j).size ∧
    X.survivors.length = (r14DonorSurvivorBank j).size ∧
    X.outside.length = (r14ExternalBank j).size ∧
    X.reserved.length = (r14ReservedBank j).size := by
  fin_cases j <;> decide +kernel

abbrev R14ActualBank (j : Fin 10) :=
  let X := r14EmbeddingData j
  (Fin X.units.length ⊕ Fin X.survivors.length) ⊕
    (Fin X.outside.length ⊕ Fin X.reserved.length)

def r14ActualBankTransport (j : Fin 10) : R14ActualBank j ≃ R14NestedBank j :=
  let h := r14_bank_sizes j
  Equiv.sumCongr (Equiv.sumCongr (finCongr h.1) (finCongr h.2.1))
    (Equiv.sumCongr (finCongr h.2.2.1) (finCongr h.2.2.2))

noncomputable def r14ActualBankEquiv (j : Fin 10) : R14ActualBank j ≃ Fin 26 :=
  (r14ActualBankTransport j).trans (r14NestedBankEquiv j)

#print axioms r14ActualBankEquiv
end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169

/-- Raw middle readback, distinct from the surviving combination coordinate
whose actual middle is expanded by the donor frame. -/
def r14BankActualMiddle (s : Fin 10) : R14ActualBank s → Option ℕ :=
  let X := r14EmbeddingData s
  Sum.elim
    (Sum.elim (fun i : Fin X.units.length => some (X.base+X.units[i.val]))
              (fun _ : Fin X.survivors.length => none))
    (Sum.elim (fun i : Fin X.outside.length => some X.outside[i.val])
              (fun i : Fin X.reserved.length => some (X.succBase+X.reserved[i.val])))

theorem r14BankBind (s : Fin 10) : ∀ j : R14ActualBank s,
    r14BankActualMiddle s j =
      r14ReceiptMiddleLiteral s (r14BankToReceipt s (r14ActualBankTransport s j)) := by
  fin_cases s <;> decide +kernel

theorem r14BankBind_equiv (s : Fin 10) (j : R14ActualBank s) :
    r14BankActualMiddle s j = r14ReceiptMiddleLiteral s (r14ActualBankEquiv s j) :=
  r14BankBind s j

#print axioms r14BankBind_equiv
end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split172
noncomputable section

abbrev R14FrozenReceiverFrame := Fin 40 ⊕ Fin 26 ≃ Fin 66
abbrev R14FrozenSuccessorFrame (j : Fin 10) :=
  let X := r14EmbeddingData j
  Fin X.s ⊕ Fin (66-X.s) ≃ Fin 66
abbrev R14FrozenDonorFrame (j : Fin 10) :=
  let X := r14EmbeddingData j
  Fin (66-X.s) ⊕ Fin 13 ≃ Fin X.m

def r14NestedLiteral (j : Fin 10) (S : R14FrozenSuccessorFrame j)
    (D : R14FrozenReceiverFrame) (E : R14FrozenDonorFrame j) :
    Matrix (Fin 26) (Fin 26) (MvPolynomial (RawVar 593 66) ℂ) :=
  let X := r14EmbeddingData j
  let h := r14_embedding_ok j
  frozenNestedMatrix (r14FrozenLabels X h) S D E (r14UnitsEmb X h)
    (r14SurvivesEmb X h) X.cutoff (r14ActualBankEquiv j)

theorem r14_nested_literal_local (j : Fin 10) (S : R14FrozenSuccessorFrame j)
    (D : R14FrozenReceiverFrame) (E : R14FrozenDonorFrame j)
    (hSD : ∀ u v, outPart S u≠outPart D v) :
    ∃ p : RawVar 593 66 → ℂ, (r14NestedLiteral j S D E).map (eval p)=1 := by
  let X := r14EmbeddingData j
  let h := r14_embedding_ok j
  obtain ⟨p, hp, _, _⟩ := frozen_nested_vandermonde_local
    (r14FrozenLabels X h) S D E (r14UnitsEmb X h) (r14SurvivesEmb X h) X.cutoff
    (r14ActualBankEquiv j) hSD h.m_eq h.cutoff_lo h.cutoff_hi (r14_units_cutoff X h)
  exact ⟨p,hp⟩

/-- The two successor charts are frozen by width before any evaluation. -/
theorem r14SuccessorSize (j : Fin 10) : (r14EmbeddingData j).s≤66 := by
  fin_cases j <;> decide +kernel

def r14SuccessorAtWidth (D : R14FrozenReceiverFrame) (n : ℕ)
    (hn : n≤66) (hcap : 66-n≤40) : Fin n ⊕ Fin (66-n) ≃ Fin 66 :=
  Classical.choose (choose_fixed_successor_frame (b:=66) (s:=n) (t:=40)
    D (Nat.add_sub_of_le hn) hcap)

def r14FixedS (D : R14FrozenReceiverFrame) (j : Fin 10) : R14FrozenSuccessorFrame j :=
  r14SuccessorAtWidth D (r14EmbeddingData j).s (r14SuccessorSize j) (r14_embedding_ok j).width

theorem r14_fixed_disj (D : R14FrozenReceiverFrame) (j : Fin 10)
    (u : Fin (66-(r14EmbeddingData j).s)) (v : Fin 26) :
    outPart (r14FixedS D j) u≠outPart D v :=
  Classical.choose_spec (choose_fixed_successor_frame (b:=66) (s:=(r14EmbeddingData j).s)
    (t:=40) D (Nat.add_sub_of_le (r14SuccessorSize j)) (r14_embedding_ok j).width) u v

theorem r14_chart_shape (j : Fin 10) :
    let X := r14EmbeddingData j
    if X.base=434 then X.m=40 ∧ X.s=39 else X.m=39 ∧ X.s=40 := by
  fin_cases j <;> decide +kernel

def r14FixedE (E11 : Fin 27 ⊕ Fin 13 ≃ Fin 40) (E12 : Fin 26 ⊕ Fin 13 ≃ Fin 39)
    (j : Fin 10) : R14FrozenDonorFrame j :=
  if h : (r14EmbeddingData j).base=434 then
    let h' := if_pos h ▸ r14_chart_shape j
    (by change Fin (66-(r14EmbeddingData j).s) ⊕ Fin 13 ≃ Fin (r14EmbeddingData j).m; rw [h'.1,h'.2]; exact E11)
  else
    let h' := if_neg h ▸ r14_chart_shape j
    (by change Fin (66-(r14EmbeddingData j).s) ⊕ Fin 13 ≃ Fin (r14EmbeddingData j).m; rw [h'.1,h'.2]; exact E12)

#print axioms r14FixedE
#print axioms r14_fixed_disj

#print axioms r14_nested_literal_local
end
end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split159.Pilot RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split172
noncomputable section

def r14BankRawEval (s : Fin 10) (S : R14FrozenSuccessorFrame s)
    (E : R14FrozenDonorFrame s) (x : Params→ℂ) (j : R14ActualBank s) : Coords 66 :=
  let X := r14EmbeddingData s
  let h := r14_embedding_ok s
  fun k => eval x (nestedRow (r14FrozenLabels X h) S E
    (r14UnitsEmb X h) (r14SurvivesEmb X h) X.cutoff j k)

private theorem r14_receiver_labels (s : Fin 10) :
    (r14FrozenLabels (r14EmbeddingData s) (r14_embedding_ok s)).receiver=lab roster 14 := by
  apply Function.Embedding.ext
  intro i
  exact Fin.ext ((roster_number 14 i).symm)

/-- Rank witness columns are evaluated at the actual shared middle tuple, using
the exact receipt column order, without reusing the local witness coordinates. -/
theorem r14_nested_middle_projected (s : Fin 10) (S : R14FrozenSuccessorFrame s)
    (D : R14FrozenReceiverFrame) (E : R14FrozenDonorFrame s) (x : Params→ℂ) (j : Fin 26) :
    vecMul (r14BankRawEval s S E x ((r14ActualBankEquiv s).symm j))
      (literalHeadQuotient (s:=40) (b:=66) D (labels (midRaw x) (lab roster 14))) =
      ((r14NestedLiteral s S D E).map (eval x)).col j := by
  have h := frozen_nested_column
    (r14FrozenLabels (r14EmbeddingData s) (r14_embedding_ok s)) S D E
    (r14UnitsEmb (r14EmbeddingData s) (r14_embedding_ok s))
    (r14SurvivesEmb (r14EmbeddingData s) (r14_embedding_ok s))
    (r14EmbeddingData s).cutoff (r14ActualBankEquiv s) x j
  dsimp only at h
  rw [r14_receiver_labels] at h
  exact h

#print axioms r14_nested_middle_projected
end
end RectangularH3.SmallWide.Split169
