import Mathlib.Tactic.FinCases
import Mathlib.Logic.Equiv.Fin.Basic
import SplitFrozenNestedVandermonde172
import SplitFullChart165


namespace RectangularH3.SmallWide.Split169

def r5NestedSlots (s : Fin 14) : Fin 39 := (#[7,8,9,10,11,12,13,14,26,27,28,29,30,31] : Array (Fin 39))[s.val]!

def r5ReceiptMiddleLiteral (s : Fin 14) : Fin 26 → Option ℕ :=
  fun j => ((#[#[some 77,some 78,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 132,none,none,none,none,none,none,none,none,none,none,none,none,none,some 104],#[some 246,some 247,some 248,some 249,some 250,some 251,some 252,some 253,some 254,some 255,some 256,some 133,some 132,none,none,none,none,none,none,none,none,none,none,none,none,some 105],#[some 257,some 258,some 259,some 260,some 261,some 262,some 263,some 264,some 265,some 266,some 267,some 134,some 132,some 133,none,none,none,none,none,none,none,none,none,none,none,some 106],#[some 268,some 269,some 270,some 271,some 272,some 273,some 274,some 275,some 276,some 277,some 278,some 135,some 132,some 133,some 134,none,none,none,none,none,none,none,none,none,none,some 107],#[some 279,some 280,some 281,some 282,some 283,some 284,some 285,some 286,some 287,some 288,some 289,some 136,some 132,some 133,some 134,some 135,none,none,none,none,none,none,none,none,none,some 108],#[some 290,some 291,some 292,some 293,some 294,some 295,some 296,some 297,some 298,some 299,some 300,some 137,some 132,some 133,some 134,some 135,some 136,none,none,none,none,none,none,none,none,some 109],#[some 301,some 302,some 303,some 304,some 305,some 306,some 307,some 308,some 309,some 310,some 311,some 138,some 132,some 133,some 134,some 135,some 136,some 137,none,none,none,none,none,none,none,some 110],#[some 312,some 313,some 314,some 315,some 316,some 317,some 318,some 319,some 320,some 321,some 322,some 323,some 324,some 325,some 142,some 132,some 133,some 134,some 135,some 136,some 137,some 138,none,none,none,some 96],#[some 498,some 499,some 500,some 501,some 111,none,none,none,none,none,none,none,some 151,some 144,some 145,some 146,some 147,some 148,some 149,some 150,some 152,some 153,some 154,some 155,some 156,some 157],#[some 502,some 503,some 504,some 505,some 112,some 111,none,none,none,none,none,none,some 152,some 144,some 145,some 146,some 147,some 148,some 149,some 150,some 151,some 153,some 154,some 155,some 156,some 157],#[some 506,some 507,some 508,some 509,some 113,some 111,some 112,none,none,none,none,none,some 153,some 144,some 145,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 154,some 155,some 156,some 157],#[some 510,some 511,some 512,some 513,some 114,some 111,some 112,some 113,none,none,none,none,some 154,some 144,some 145,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 153,some 155,some 156,some 157],#[some 514,some 515,some 516,some 517,some 115,some 111,some 112,some 113,some 114,none,none,none,some 155,some 144,some 145,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 153,some 154,some 156,some 157],#[some 518,some 519,some 520,some 521,some 116,some 111,some 112,some 113,some 114,some 115,none,none,some 156,some 144,some 145,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 153,some 154,some 155,some 157]] : Array (Array (Option ℕ)))[s.val]!)[j.val]!

def r5NestedThird (s : Fin 14) : Fin 26 → Fin 593 :=
  fun j => ((#[#[77,78,237,238,239,240,241,242,243,244,245,132,132,132,132,132,132,132,132,132,132,132,132,132,132,104],#[246,247,248,249,250,251,252,253,254,255,256,133,133,133,133,133,133,133,133,133,133,133,133,133,133,105],#[257,258,259,260,261,262,263,264,265,266,267,134,134,134,134,134,134,134,134,134,134,134,134,134,134,106],#[268,269,270,271,272,273,274,275,276,277,278,135,135,135,135,135,135,135,135,135,135,135,135,135,135,107],#[279,280,281,282,283,284,285,286,287,288,289,136,136,136,136,136,136,136,136,136,136,136,136,136,136,108],#[290,291,292,293,294,295,296,297,298,299,300,137,137,137,137,137,137,137,137,137,137,137,137,137,137,109],#[301,302,303,304,305,306,307,308,309,310,311,138,138,138,138,138,138,138,138,138,138,138,138,138,138,110],#[312,313,314,315,316,317,318,319,320,321,322,323,324,325,142,142,142,142,142,142,142,142,142,142,142,96],#[498,499,500,501,111,111,111,111,111,111,111,111,151,151,151,151,151,151,151,151,151,151,151,151,151,151],#[502,503,504,505,112,112,112,112,112,112,112,112,152,152,152,152,152,152,152,152,152,152,152,152,152,152],#[506,507,508,509,113,113,113,113,113,113,113,113,153,153,153,153,153,153,153,153,153,153,153,153,153,153],#[510,511,512,513,114,114,114,114,114,114,114,114,154,154,154,154,154,154,154,154,154,154,154,154,154,154],#[514,515,516,517,115,115,115,115,115,115,115,115,155,155,155,155,155,155,155,155,155,155,155,155,155,155],#[518,519,520,521,116,116,116,116,116,116,116,116,156,156,156,156,156,156,156,156,156,156,156,156,156,156]] : Array (Array (Fin 593)))[s.val]!)[j.val]!

end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169

structure R5EmbeddingData where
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

def r5EmbeddingData : Fin 14 → R5EmbeddingData
  | 0 => ⟨40,39,118,158,14,[14],[0,1,2,3,4,5,6,7,8,9,10,11,12],[77,78,237,238,239,240,241,242,243,244,245,104],[]⟩
  | 1 => ⟨40,39,118,158,14,[14,15],[1,2,3,4,5,6,7,8,9,10,11,12],[246,247,248,249,250,251,252,253,254,255,256,105],[]⟩
  | 2 => ⟨40,39,118,158,14,[14,15,16],[2,3,4,5,6,7,8,9,10,11,12],[257,258,259,260,261,262,263,264,265,266,267,106],[]⟩
  | 3 => ⟨40,39,118,158,14,[14,15,16,17],[3,4,5,6,7,8,9,10,11,12],[268,269,270,271,272,273,274,275,276,277,278,107],[]⟩
  | 4 => ⟨40,39,118,158,14,[14,15,16,17,18],[4,5,6,7,8,9,10,11,12],[279,280,281,282,283,284,285,286,287,288,289,108],[]⟩
  | 5 => ⟨40,39,118,158,14,[14,15,16,17,18,19],[5,6,7,8,9,10,11,12],[290,291,292,293,294,295,296,297,298,299,300,109],[]⟩
  | 6 => ⟨40,39,118,158,14,[14,15,16,17,18,19,20],[6,7,8,9,10,11,12],[301,302,303,304,305,306,307,308,309,310,311,110],[]⟩
  | 7 => ⟨40,39,118,158,14,[14,15,16,17,18,19,20,24],[10,11,12],[312,313,314,315,316,317,318,319,320,321,322,323,324,325,96],[]⟩
  | 8 => ⟨39,40,79,118,26,[32],[6,7,8,9,10,11,12],[498,499,500,501],[33,26,27,28,29,30,31,32,34,35,36,37,38,39]⟩
  | 9 => ⟨39,40,79,118,26,[32,33],[7,8,9,10,11,12],[502,503,504,505],[34,26,27,28,29,30,31,32,33,35,36,37,38,39]⟩
  | 10 => ⟨39,40,79,118,26,[32,33,34],[8,9,10,11,12],[506,507,508,509],[35,26,27,28,29,30,31,32,33,34,36,37,38,39]⟩
  | 11 => ⟨39,40,79,118,26,[32,33,34,35],[9,10,11,12],[510,511,512,513],[36,26,27,28,29,30,31,32,33,34,35,37,38,39]⟩
  | 12 => ⟨39,40,79,118,26,[32,33,34,35,36],[10,11,12],[514,515,516,517],[37,26,27,28,29,30,31,32,33,34,35,36,38,39]⟩
  | 13 => ⟨39,40,79,118,26,[32,33,34,35,36,37],[11,12],[518,519,520,521],[38,26,27,28,29,30,31,32,33,34,35,36,37,39]⟩
  | _ => default


/-- Ledger constraints checked once per actual seat, not pairwise across the large label set. -/
structure R5EmbeddingOK (X : R5EmbeddingData) : Prop where
  m_eq : (66-X.s)+13=X.m
  width : 66-X.s ≤ 40
  cutoff_lo : 13 ≤ X.cutoff
  cutoff_hi : X.cutoff ≤ X.m
  bank_sum : (X.units.length+X.survivors.length)+(X.outside.length+X.reserved.length)=26
  phys_bounds : X.base+X.m ≤ 593 ∧ X.succBase+X.s ≤ 593
  intervals :
    (X.base+X.m ≤ X.succBase ∨ X.succBase+X.s ≤ X.base) ∧
    (X.base+X.m ≤ 197 ∨ 237 ≤ X.base) ∧
    (X.succBase+X.s ≤ 197 ∨ 237 ≤ X.succBase)
  units_nd : X.units.Nodup
  survives_nd : X.survivors.Nodup
  outside_nd : X.outside.Nodup
  reserved_nd : X.reserved.Nodup
  units_ok : X.units.all (fun j => (X.cutoff≤j) && (j<X.m))=true
  survives_ok : X.survivors.all (fun j => j<13)=true
  outside_ok : X.outside.all (fun j => (j<593) &&
    ((j<X.base)||(X.base+X.m≤j)) &&
    ((j<X.succBase)||(X.succBase+X.s≤j)) &&
    ((j<197)||(237≤j)))=true
  reserved_ok : X.reserved.all (fun j => j<X.s)=true

set_option maxHeartbeats 3000000 in
theorem r5_embedding_ok (j : Fin 14) : R5EmbeddingOK (r5EmbeddingData j) := by
  fin_cases j <;> constructor <;> decide +kernel

private theorem get_mem_exact5 (L : List ℕ) (j : Fin L.length) : L[j.val] ∈ L :=
  List.getElem_mem j.isLt

def embedList5 (L : List ℕ) (n : ℕ) (hnd : L.Nodup)
    (h : ∀ j ∈ L, j<n) : Fin L.length ↪ Fin n where
  toFun j := ⟨L[j.val],h _ (get_mem_exact5 L j)⟩
  inj' := fun i j he => Fin.ext ((List.getElem_inj hnd).mp (congrArg Fin.val he))

theorem get_units_bounds5 (X : R5EmbeddingData) (h : R5EmbeddingOK X)
    (j : ℕ) (hj : j∈X.units) : X.cutoff≤j ∧ j<X.m := by
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using List.all_eq_true.mp h.units_ok j hj

theorem get_outside_bounds5 (X : R5EmbeddingData) (h : R5EmbeddingOK X)
    (j : ℕ) (hj : j∈X.outside) :
    ((j<593 ∧ (j<X.base ∨ X.base+X.m≤j)) ∧
      (j<X.succBase ∨ X.succBase+X.s≤j)) ∧
      (j<197 ∨ 237≤j) := by
  simpa only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] using List.all_eq_true.mp h.outside_ok j hj

def r5UnitsEmb (X : R5EmbeddingData) (h : R5EmbeddingOK X) : Fin X.units.length ↪ Fin X.m :=
  embedList5 X.units X.m h.units_nd fun j hj => (get_units_bounds5 X h j hj).2

theorem r5_units_cutoff (X : R5EmbeddingData) (h : R5EmbeddingOK X) (j : Fin X.units.length) :
    X.cutoff≤(r5UnitsEmb X h j).val :=
  (get_units_bounds5 X h _ (get_mem_exact5 X.units j)).1

def r5SurvivesEmb (X : R5EmbeddingData) (h : R5EmbeddingOK X) :
    Fin X.survivors.length ↪ Fin 13 :=
  embedList5 X.survivors 13 h.survives_nd fun j hj => by
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp h.survives_ok j hj

def r5ReservedEmb (X : R5EmbeddingData) (h : R5EmbeddingOK X) :
    Fin X.reserved.length ↪ Fin X.s :=
  embedList5 X.reserved X.s h.reserved_nd fun j hj => by
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp h.reserved_ok j hj

def r5OutsideEmb (X : R5EmbeddingData) (h : R5EmbeddingOK X) :
    Fin X.outside.length ↪ Fin 593 :=
  embedList5 X.outside 593 h.outside_nd fun j hj => (get_outside_bounds5 X h j hj).1.1.1

#print axioms r5_embedding_ok
#print axioms r5UnitsEmb
end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169

private def offset593 {n : ℕ} (a : ℕ) (h : a+n≤593) : Fin n ↪ Fin 593 where
  toFun j := ⟨a+j.val, by have := j.isLt; omega⟩
  inj' := by
    intro i j e
    exact Fin.ext (by have e' := congrArg Fin.val e; change a+i.val=a+j.val at e'; omega)

private theorem offset593_val {n : ℕ} (a : ℕ) (h : a+n≤593) (j : Fin n) :
    (offset593 a h j).val=a+j.val := rfl

theorem r5OutsideMembership (X : R5EmbeddingData) (h : R5EmbeddingOK X) (j : Fin X.outside.length) :
    (r5OutsideEmb X h j).val∈X.outside := List.getElem_mem j.isLt

def r5FrozenLabels (X : R5EmbeddingData) (h : R5EmbeddingOK X) :
    RectangularH3.SmallWide.Split172.Labels 593 X.m X.s 40 X.outside.length X.reserved.length where
  donor := offset593 X.base h.phys_bounds.1
  successor := offset593 X.succBase h.phys_bounds.2
  receiver := offset593 197 (by decide)
  ordinary := r5OutsideEmb X h
  reserved := r5ReservedEmb X h
  distinct := by
    rintro (i|(i|(i|i))) (j|(j|(j|j))) e
    all_goals simp only [Sum.elim_inl,Sum.elim_inr] at e
    all_goals have z := congrArg Fin.val e
    all_goals try simp only [offset593_val] at z
    all_goals have hi := i.isLt; have hj := j.isLt
    all_goals obtain ⟨a,b,c⟩ := h.intervals
    all_goals try have oi := get_outside_bounds5 X h _ (r5OutsideMembership X h i)
    all_goals try have oj := get_outside_bounds5 X h _ (r5OutsideMembership X h j)
    all_goals try simp only [Sum.inl.injEq,Sum.inr.injEq]
    all_goals
      first
      | exact Fin.ext (by omega)
      | exact (r5OutsideEmb X h).injective e
      | exfalso; omega

#print axioms r5FrozenLabels
end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169

def r5DonorUnitBank (s : Fin 14) : Array (Fin 26) :=
  (#[#[11],#[12,11],#[12,13,11],#[12,13,14,11],#[12,13,14,15,11],#[12,13,14,15,16,11],#[12,13,14,15,16,17,11],#[15,16,17,18,19,20,21,14],#[4],#[5,4],#[5,6,4],#[5,6,7,4],#[5,6,7,8,4],#[5,6,7,8,9,4]] : Array (Array (Fin 26)))[s.val]!

def r5DonorSurvivorBank (s : Fin 14) : Array (Fin 26) :=
  (#[#[12,13,14,15,16,17,18,19,20,21,22,23,24],#[13,14,15,16,17,18,19,20,21,22,23,24],#[14,15,16,17,18,19,20,21,22,23,24],#[15,16,17,18,19,20,21,22,23,24],#[16,17,18,19,20,21,22,23,24],#[17,18,19,20,21,22,23,24],#[18,19,20,21,22,23,24],#[22,23,24],#[5,6,7,8,9,10,11],#[6,7,8,9,10,11],#[7,8,9,10,11],#[8,9,10,11],#[9,10,11],#[10,11]] : Array (Array (Fin 26)))[s.val]!

def r5ExternalBank (s : Fin 14) : Array (Fin 26) :=
  (#[#[0,1,2,3,4,5,6,7,8,9,10,25],#[0,1,2,3,4,5,6,7,8,9,10,25],#[0,1,2,3,4,5,6,7,8,9,10,25],#[0,1,2,3,4,5,6,7,8,9,10,25],#[0,1,2,3,4,5,6,7,8,9,10,25],#[0,1,2,3,4,5,6,7,8,9,10,25],#[0,1,2,3,4,5,6,7,8,9,10,25],#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,25],#[0,1,2,3],#[0,1,2,3],#[0,1,2,3],#[0,1,2,3],#[0,1,2,3],#[0,1,2,3]] : Array (Array (Fin 26)))[s.val]!

def r5ReservedBank (s : Fin 14) : Array (Fin 26) :=
  (#[#[],#[],#[],#[],#[],#[],#[],#[],#[12,13,14,15,16,17,18,19,20,21,22,23,24,25],#[12,13,14,15,16,17,18,19,20,21,22,23,24,25],#[12,13,14,15,16,17,18,19,20,21,22,23,24,25],#[12,13,14,15,16,17,18,19,20,21,22,23,24,25],#[12,13,14,15,16,17,18,19,20,21,22,23,24,25],#[12,13,14,15,16,17,18,19,20,21,22,23,24,25]] : Array (Array (Fin 26)))[s.val]!


abbrev R5NestedBank (s : Fin 14) :=
  (Fin (r5DonorUnitBank s).size ⊕ Fin (r5DonorSurvivorBank s).size) ⊕
    (Fin (r5ExternalBank s).size ⊕ Fin (r5ReservedBank s).size)

def r5BankToReceipt (s : Fin 14) : R5NestedBank s → Fin 26 :=
  Sum.elim (Sum.elim (fun i => (r5DonorUnitBank s)[i.val])
                    (fun i => (r5DonorSurvivorBank s)[i.val]))
           (Sum.elim (fun i => (r5ExternalBank s)[i.val])
                    (fun i => (r5ReservedBank s)[i.val]))

set_option maxHeartbeats 3000000 in
theorem r5BankBijective (s : Fin 14) : Function.Bijective (r5BankToReceipt s) := by
  unfold Function.Bijective Function.Injective Function.Surjective
  fin_cases s <;> decide +kernel

noncomputable def r5NestedBankEquiv (s : Fin 14) : R5NestedBank s ≃ Fin 26 :=
  Equiv.ofBijective (r5BankToReceipt s) (r5BankBijective s)

/-- A banked rank chart may use this exact order (rather than a new chart).
The direction of the equivalence is bank to physical receipt. -/
def r5BankThird (s : Fin 14) (j : R5NestedBank s) : Fin 593 :=
  r5NestedThird s (r5BankToReceipt s j)

def r5BankMiddle (s : Fin 14) (j : R5NestedBank s) : Option ℕ :=
  r5ReceiptMiddleLiteral s (r5BankToReceipt s j)

#print axioms r5BankBijective
#print axioms r5NestedBankEquiv
end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169

theorem r5_bank_sizes (j : Fin 14) :
    let X := r5EmbeddingData j
    X.units.length = (r5DonorUnitBank j).size ∧
    X.survivors.length = (r5DonorSurvivorBank j).size ∧
    X.outside.length = (r5ExternalBank j).size ∧
    X.reserved.length = (r5ReservedBank j).size := by
  fin_cases j <;> decide +kernel

abbrev R5ActualBank (j : Fin 14) :=
  let X := r5EmbeddingData j
  (Fin X.units.length ⊕ Fin X.survivors.length) ⊕
    (Fin X.outside.length ⊕ Fin X.reserved.length)

def r5ActualBankTransport (j : Fin 14) : R5ActualBank j ≃ R5NestedBank j :=
  let h := r5_bank_sizes j
  Equiv.sumCongr (Equiv.sumCongr (finCongr h.1) (finCongr h.2.1))
    (Equiv.sumCongr (finCongr h.2.2.1) (finCongr h.2.2.2))

noncomputable def r5ActualBankEquiv (j : Fin 14) : R5ActualBank j ≃ Fin 26 :=
  (r5ActualBankTransport j).trans (r5NestedBankEquiv j)

#print axioms r5ActualBankEquiv
end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169

/-- Raw middle readback, distinct from the surviving combination coordinate
whose actual middle is expanded by the donor frame. -/
def r5BankActualMiddle (s : Fin 14) : R5ActualBank s → Option ℕ :=
  let X := r5EmbeddingData s
  Sum.elim
    (Sum.elim (fun i : Fin X.units.length => some (X.base+X.units[i.val]))
              (fun _ : Fin X.survivors.length => none))
    (Sum.elim (fun i : Fin X.outside.length => some X.outside[i.val])
              (fun i : Fin X.reserved.length => some (X.succBase+X.reserved[i.val])))

theorem r5BankBind (s : Fin 14) : ∀ j : R5ActualBank s,
    r5BankActualMiddle s j =
      r5ReceiptMiddleLiteral s (r5BankToReceipt s (r5ActualBankTransport s j)) := by
  fin_cases s <;> decide +kernel

theorem r5BankBind_equiv (s : Fin 14) (j : R5ActualBank s) :
    r5BankActualMiddle s j = r5ReceiptMiddleLiteral s (r5ActualBankEquiv s j) :=
  r5BankBind s j

#print axioms r5BankBind_equiv
end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split172
noncomputable section

abbrev R5FrozenReceiverFrame := Fin 40 ⊕ Fin 26 ≃ Fin 66
abbrev R5FrozenSuccessorFrame (j : Fin 14) :=
  let X := r5EmbeddingData j
  Fin X.s ⊕ Fin (66-X.s) ≃ Fin 66
abbrev R5FrozenDonorFrame (j : Fin 14) :=
  let X := r5EmbeddingData j
  Fin (66-X.s) ⊕ Fin 13 ≃ Fin X.m

def r5NestedLiteral (j : Fin 14) (S : R5FrozenSuccessorFrame j)
    (D : R5FrozenReceiverFrame) (E : R5FrozenDonorFrame j) :
    Matrix (Fin 26) (Fin 26) (MvPolynomial (RawVar 593 66) ℂ) :=
  let X := r5EmbeddingData j
  let h := r5_embedding_ok j
  frozenNestedMatrix (r5FrozenLabels X h) S D E (r5UnitsEmb X h)
    (r5SurvivesEmb X h) X.cutoff (r5ActualBankEquiv j)

theorem r5_nested_literal_local (j : Fin 14) (S : R5FrozenSuccessorFrame j)
    (D : R5FrozenReceiverFrame) (E : R5FrozenDonorFrame j)
    (hSD : ∀ u v, outPart S u≠outPart D v) :
    ∃ p : RawVar 593 66 → ℂ, (r5NestedLiteral j S D E).map (eval p)=1 := by
  let X := r5EmbeddingData j
  let h := r5_embedding_ok j
  obtain ⟨p, hp, _, _⟩ := frozen_nested_vandermonde_local
    (r5FrozenLabels X h) S D E (r5UnitsEmb X h) (r5SurvivesEmb X h) X.cutoff
    (r5ActualBankEquiv j) hSD h.m_eq h.cutoff_lo h.cutoff_hi (r5_units_cutoff X h)
  exact ⟨p,hp⟩

/-- The two successor charts are frozen by width before any evaluation. -/
theorem r5SuccessorSize (j : Fin 14) : (r5EmbeddingData j).s≤66 := by
  fin_cases j <;> decide +kernel

def r5SuccessorAtWidth (D : R5FrozenReceiverFrame) (n : ℕ)
    (hn : n≤66) (hcap : 66-n≤40) : Fin n ⊕ Fin (66-n) ≃ Fin 66 :=
  Classical.choose (choose_fixed_successor_frame (b:=66) (s:=n) (t:=40)
    D (Nat.add_sub_of_le hn) hcap)

def r5FixedS (D : R5FrozenReceiverFrame) (j : Fin 14) : R5FrozenSuccessorFrame j :=
  r5SuccessorAtWidth D (r5EmbeddingData j).s (r5SuccessorSize j) (r5_embedding_ok j).width

theorem r5_fixed_disj (D : R5FrozenReceiverFrame) (j : Fin 14)
    (u : Fin (66-(r5EmbeddingData j).s)) (v : Fin 26) :
    outPart (r5FixedS D j) u≠outPart D v :=
  Classical.choose_spec (choose_fixed_successor_frame (b:=66) (s:=(r5EmbeddingData j).s)
    (t:=40) D (Nat.add_sub_of_le (r5SuccessorSize j)) (r5_embedding_ok j).width) u v

theorem r5_chart_shape (j : Fin 14) :
    let X := r5EmbeddingData j
    if X.base=79 then X.m=39 ∧ X.s=40 else X.m=40 ∧ X.s=39 := by
  fin_cases j <;> decide +kernel

def r5FixedE (E2 : Fin 26 ⊕ Fin 13 ≃ Fin 39) (E3 : Fin 27 ⊕ Fin 13 ≃ Fin 40)
    (j : Fin 14) : R5FrozenDonorFrame j :=
  if h : (r5EmbeddingData j).base=79 then
    let h' := if_pos h ▸ r5_chart_shape j
    (by change Fin (66-(r5EmbeddingData j).s) ⊕ Fin 13 ≃ Fin (r5EmbeddingData j).m; rw [h'.1,h'.2]; exact E2)
  else
    let h' := if_neg h ▸ r5_chart_shape j
    (by change Fin (66-(r5EmbeddingData j).s) ⊕ Fin 13 ≃ Fin (r5EmbeddingData j).m; rw [h'.1,h'.2]; exact E3)

#print axioms r5FixedE
#print axioms r5_fixed_disj

#print axioms r5_nested_literal_local
end
end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split159.Pilot RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split172
noncomputable section

def r5BankRawEval (s : Fin 14) (S : R5FrozenSuccessorFrame s)
    (E : R5FrozenDonorFrame s) (x : Params→ℂ) (j : R5ActualBank s) : Coords 66 :=
  let X := r5EmbeddingData s
  let h := r5_embedding_ok s
  fun k => eval x (nestedRow (r5FrozenLabels X h) S E
    (r5UnitsEmb X h) (r5SurvivesEmb X h) X.cutoff j k)

private theorem r5_receiver_labels (s : Fin 14) :
    (r5FrozenLabels (r5EmbeddingData s) (r5_embedding_ok s)).receiver=lab roster 5 := by
  apply Function.Embedding.ext
  intro i
  exact Fin.ext ((roster_number 5 i).symm)

/-- Rank witness columns are evaluated at the actual shared middle tuple, using
the exact receipt column order, without reusing the local witness coordinates. -/
theorem r5_nested_middle_projected (s : Fin 14) (S : R5FrozenSuccessorFrame s)
    (D : R5FrozenReceiverFrame) (E : R5FrozenDonorFrame s) (x : Params→ℂ) (j : Fin 26) :
    vecMul (r5BankRawEval s S E x ((r5ActualBankEquiv s).symm j))
      (literalHeadQuotient (s:=40) (b:=66) D (labels (midRaw x) (lab roster 5))) =
      ((r5NestedLiteral s S D E).map (eval x)).col j := by
  have h := frozen_nested_column
    (r5FrozenLabels (r5EmbeddingData s) (r5_embedding_ok s)) S D E
    (r5UnitsEmb (r5EmbeddingData s) (r5_embedding_ok s))
    (r5SurvivesEmb (r5EmbeddingData s) (r5_embedding_ok s))
    (r5EmbeddingData s).cutoff (r5ActualBankEquiv s) x j
  dsimp only at h
  rw [r5_receiver_labels] at h
  exact h

#print axioms r5_nested_middle_projected
end
end RectangularH3.SmallWide.Split169
