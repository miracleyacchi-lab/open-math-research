import Mathlib.Tactic.FinCases
import Mathlib.Logic.Equiv.Fin.Basic
import SplitFrozenNestedVandermonde172
import SplitFullChart165


namespace RectangularH3.SmallWide.Split169

def r3NestedSlots (s : Fin 13) : Fin 39 := (#[7,8,9,10,11,12,13,26,27,28,29,30,31] : Array (Fin 39))[s.val]!

def r3ReceiptMiddleLiteral (s : Fin 13) : Fin 26 → Option ℕ :=
  fun j => ((#[#[some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 53,none,none,none,none,none,none,none,none,none,none,none,none,none,some 26],#[some 246,some 247,some 248,some 249,some 250,some 251,some 252,some 253,some 254,some 255,some 256,some 54,some 53,none,none,none,none,none,none,none,none,none,none,none,none,some 27],#[some 257,some 258,some 259,some 260,some 261,some 262,some 263,some 264,some 265,some 266,some 267,some 55,some 53,some 54,none,none,none,none,none,none,none,none,none,none,none,some 28],#[some 268,some 269,some 270,some 271,some 272,some 273,some 274,some 275,some 276,some 277,some 278,some 56,some 53,some 54,some 55,none,none,none,none,none,none,none,none,none,none,some 29],#[some 279,some 280,some 281,some 282,some 283,some 284,some 285,some 286,some 287,some 288,some 289,some 57,some 53,some 54,some 55,some 56,none,none,none,none,none,none,none,none,none,some 30],#[some 290,some 291,some 292,some 293,some 294,some 295,some 296,some 297,some 298,some 299,some 300,some 58,some 53,some 54,some 55,some 56,some 57,none,none,none,none,none,none,none,none,some 31],#[some 301,some 302,some 303,some 304,some 305,some 306,some 307,some 308,some 309,some 310,some 311,some 312,some 313,some 314,some 315,some 63,some 53,some 54,some 55,some 56,some 57,some 58,none,none,none,some 4],#[some 502,some 503,some 504,some 505,some 32,none,none,none,none,none,none,none,some 73,some 65,some 66,some 67,some 68,some 69,some 70,some 71,some 72,some 74,some 75,some 76,some 77,some 78],#[some 506,some 507,some 508,some 509,some 33,some 32,none,none,none,none,none,none,some 74,some 65,some 66,some 67,some 68,some 69,some 70,some 71,some 72,some 73,some 75,some 76,some 77,some 78],#[some 510,some 511,some 512,some 513,some 34,some 32,some 33,none,none,none,none,none,some 75,some 65,some 66,some 67,some 68,some 69,some 70,some 71,some 72,some 73,some 74,some 76,some 77,some 78],#[some 514,some 515,some 516,some 517,some 35,some 32,some 33,some 34,none,none,none,none,some 76,some 65,some 66,some 67,some 68,some 69,some 70,some 71,some 72,some 73,some 74,some 75,some 77,some 78],#[some 518,some 519,some 520,some 521,some 36,some 32,some 33,some 34,some 35,none,none,none,some 77,some 65,some 66,some 67,some 68,some 69,some 70,some 71,some 72,some 73,some 74,some 75,some 76,some 78],#[some 522,some 523,some 524,some 525,some 526,some 38,some 32,some 33,some 34,some 35,some 36,none,some 72,some 65,some 66,some 67,some 68,some 69,some 70,some 71,some 73,some 74,some 75,some 76,some 77,some 78]] : Array (Array (Option ℕ)))[s.val]!)[j.val]!

def r3NestedThird (s : Fin 13) : Fin 26 → Fin 593 :=
  fun j => ((#[#[235,236,237,238,239,240,241,242,243,244,245,53,53,53,53,53,53,53,53,53,53,53,53,53,53,26],#[246,247,248,249,250,251,252,253,254,255,256,54,54,54,54,54,54,54,54,54,54,54,54,54,54,27],#[257,258,259,260,261,262,263,264,265,266,267,55,55,55,55,55,55,55,55,55,55,55,55,55,55,28],#[268,269,270,271,272,273,274,275,276,277,278,56,56,56,56,56,56,56,56,56,56,56,56,56,56,29],#[279,280,281,282,283,284,285,286,287,288,289,57,57,57,57,57,57,57,57,57,57,57,57,57,57,30],#[290,291,292,293,294,295,296,297,298,299,300,58,58,58,58,58,58,58,58,58,58,58,58,58,58,31],#[301,302,303,304,305,306,307,308,309,310,311,312,313,314,315,63,63,63,63,63,63,63,63,63,63,4],#[502,503,504,505,32,32,32,32,32,32,32,32,73,73,73,73,73,73,73,73,73,73,73,73,73,73],#[506,507,508,509,33,33,33,33,33,33,33,33,74,74,74,74,74,74,74,74,74,74,74,74,74,74],#[510,511,512,513,34,34,34,34,34,34,34,34,75,75,75,75,75,75,75,75,75,75,75,75,75,75],#[514,515,516,517,35,35,35,35,35,35,35,35,76,76,76,76,76,76,76,76,76,76,76,76,76,76],#[518,519,520,521,36,36,36,36,36,36,36,36,77,77,77,77,77,77,77,77,77,77,77,77,77,77],#[522,523,524,525,526,38,38,38,38,38,38,38,72,72,72,72,72,72,72,72,72,72,72,72,72,72]] : Array (Array (Fin 593)))[s.val]!)[j.val]!

end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169

structure R3EmbeddingData where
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

def r3EmbeddingData : Fin 13 → R3EmbeddingData
  | 0 => ⟨40,39,39,79,14,[14],[0,1,2,3,4,5,6,7,8,9,10,11,12],[235,236,237,238,239,240,241,242,243,244,245,26],[]⟩
  | 1 => ⟨40,39,39,79,14,[14,15],[1,2,3,4,5,6,7,8,9,10,11,12],[246,247,248,249,250,251,252,253,254,255,256,27],[]⟩
  | 2 => ⟨40,39,39,79,14,[14,15,16],[2,3,4,5,6,7,8,9,10,11,12],[257,258,259,260,261,262,263,264,265,266,267,28],[]⟩
  | 3 => ⟨40,39,39,79,14,[14,15,16,17],[3,4,5,6,7,8,9,10,11,12],[268,269,270,271,272,273,274,275,276,277,278,29],[]⟩
  | 4 => ⟨40,39,39,79,14,[14,15,16,17,18],[4,5,6,7,8,9,10,11,12],[279,280,281,282,283,284,285,286,287,288,289,30],[]⟩
  | 5 => ⟨40,39,39,79,14,[14,15,16,17,18,19],[5,6,7,8,9,10,11,12],[290,291,292,293,294,295,296,297,298,299,300,31],[]⟩
  | 6 => ⟨40,39,39,79,14,[14,15,16,17,18,19,24],[10,11,12],[301,302,303,304,305,306,307,308,309,310,311,312,313,314,315,4],[]⟩
  | 7 => ⟨39,40,0,39,26,[32],[6,7,8,9,10,11,12],[502,503,504,505],[34,26,27,28,29,30,31,32,33,35,36,37,38,39]⟩
  | 8 => ⟨39,40,0,39,26,[32,33],[7,8,9,10,11,12],[506,507,508,509],[35,26,27,28,29,30,31,32,33,34,36,37,38,39]⟩
  | 9 => ⟨39,40,0,39,26,[32,33,34],[8,9,10,11,12],[510,511,512,513],[36,26,27,28,29,30,31,32,33,34,35,37,38,39]⟩
  | 10 => ⟨39,40,0,39,26,[32,33,34,35],[9,10,11,12],[514,515,516,517],[37,26,27,28,29,30,31,32,33,34,35,36,38,39]⟩
  | 11 => ⟨39,40,0,39,26,[32,33,34,35,36],[10,11,12],[518,519,520,521],[38,26,27,28,29,30,31,32,33,34,35,36,37,39]⟩
  | 12 => ⟨39,40,0,39,26,[32,33,34,35,36,38],[12],[522,523,524,525,526],[33,26,27,28,29,30,31,32,34,35,36,37,38,39]⟩
  | _ => default


/-- Ledger constraints checked once per actual seat, not pairwise across the large label set. -/
structure R3EmbeddingOK (X : R3EmbeddingData) : Prop where
  m_eq : (66-X.s)+13=X.m
  width : 66-X.s ≤ 40
  cutoff_lo : 13 ≤ X.cutoff
  cutoff_hi : X.cutoff ≤ X.m
  bank_sum : (X.units.length+X.survivors.length)+(X.outside.length+X.reserved.length)=26
  phys_bounds : X.base+X.m ≤ 593 ∧ X.succBase+X.s ≤ 593
  intervals :
    (X.base+X.m ≤ X.succBase ∨ X.succBase+X.s ≤ X.base) ∧
    (X.base+X.m ≤ 118 ∨ 158 ≤ X.base) ∧
    (X.succBase+X.s ≤ 118 ∨ 158 ≤ X.succBase)
  units_nd : X.units.Nodup
  survives_nd : X.survivors.Nodup
  outside_nd : X.outside.Nodup
  reserved_nd : X.reserved.Nodup
  units_ok : X.units.all (fun j => (X.cutoff≤j) && (j<X.m))=true
  survives_ok : X.survivors.all (fun j => j<13)=true
  outside_ok : X.outside.all (fun j => (j<593) &&
    ((j<X.base)||(X.base+X.m≤j)) &&
    ((j<X.succBase)||(X.succBase+X.s≤j)) &&
    ((j<118)||(158≤j)))=true
  reserved_ok : X.reserved.all (fun j => j<X.s)=true

set_option maxHeartbeats 3000000 in
theorem r3_embedding_ok (j : Fin 13) : R3EmbeddingOK (r3EmbeddingData j) := by
  fin_cases j <;> constructor <;> decide +kernel

private theorem get_mem_exact3 (L : List ℕ) (j : Fin L.length) : L[j.val] ∈ L :=
  List.getElem_mem j.isLt

def embedList3 (L : List ℕ) (n : ℕ) (hnd : L.Nodup)
    (h : ∀ j ∈ L, j<n) : Fin L.length ↪ Fin n where
  toFun j := ⟨L[j.val],h _ (get_mem_exact3 L j)⟩
  inj' := fun i j he => Fin.ext ((List.getElem_inj hnd).mp (congrArg Fin.val he))

theorem get_units_bounds3 (X : R3EmbeddingData) (h : R3EmbeddingOK X)
    (j : ℕ) (hj : j∈X.units) : X.cutoff≤j ∧ j<X.m := by
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using List.all_eq_true.mp h.units_ok j hj

theorem get_outside_bounds3 (X : R3EmbeddingData) (h : R3EmbeddingOK X)
    (j : ℕ) (hj : j∈X.outside) :
    ((j<593 ∧ (j<X.base ∨ X.base+X.m≤j)) ∧
      (j<X.succBase ∨ X.succBase+X.s≤j)) ∧
      (j<118 ∨ 158≤j) := by
  simpa only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] using List.all_eq_true.mp h.outside_ok j hj

def r3UnitsEmb (X : R3EmbeddingData) (h : R3EmbeddingOK X) : Fin X.units.length ↪ Fin X.m :=
  embedList3 X.units X.m h.units_nd fun j hj => (get_units_bounds3 X h j hj).2

theorem r3_units_cutoff (X : R3EmbeddingData) (h : R3EmbeddingOK X) (j : Fin X.units.length) :
    X.cutoff≤(r3UnitsEmb X h j).val :=
  (get_units_bounds3 X h _ (get_mem_exact3 X.units j)).1

def r3SurvivesEmb (X : R3EmbeddingData) (h : R3EmbeddingOK X) :
    Fin X.survivors.length ↪ Fin 13 :=
  embedList3 X.survivors 13 h.survives_nd fun j hj => by
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp h.survives_ok j hj

def r3ReservedEmb (X : R3EmbeddingData) (h : R3EmbeddingOK X) :
    Fin X.reserved.length ↪ Fin X.s :=
  embedList3 X.reserved X.s h.reserved_nd fun j hj => by
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp h.reserved_ok j hj

def r3OutsideEmb (X : R3EmbeddingData) (h : R3EmbeddingOK X) :
    Fin X.outside.length ↪ Fin 593 :=
  embedList3 X.outside 593 h.outside_nd fun j hj => (get_outside_bounds3 X h j hj).1.1.1

#print axioms r3_embedding_ok
#print axioms r3UnitsEmb
end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169

private def offset593 {n : ℕ} (a : ℕ) (h : a+n≤593) : Fin n ↪ Fin 593 where
  toFun j := ⟨a+j.val, by have := j.isLt; omega⟩
  inj' := by
    intro i j e
    exact Fin.ext (by have e' := congrArg Fin.val e; change a+i.val=a+j.val at e'; omega)

private theorem offset593_val {n : ℕ} (a : ℕ) (h : a+n≤593) (j : Fin n) :
    (offset593 a h j).val=a+j.val := rfl

theorem r3OutsideMembership (X : R3EmbeddingData) (h : R3EmbeddingOK X) (j : Fin X.outside.length) :
    (r3OutsideEmb X h j).val∈X.outside := List.getElem_mem j.isLt

def r3FrozenLabels (X : R3EmbeddingData) (h : R3EmbeddingOK X) :
    RectangularH3.SmallWide.Split172.Labels 593 X.m X.s 40 X.outside.length X.reserved.length where
  donor := offset593 X.base h.phys_bounds.1
  successor := offset593 X.succBase h.phys_bounds.2
  receiver := offset593 118 (by decide)
  ordinary := r3OutsideEmb X h
  reserved := r3ReservedEmb X h
  distinct := by
    rintro (i|(i|(i|i))) (j|(j|(j|j))) e
    all_goals simp only [Sum.elim_inl,Sum.elim_inr] at e
    all_goals have z := congrArg Fin.val e
    all_goals try simp only [offset593_val] at z
    all_goals have hi := i.isLt; have hj := j.isLt
    all_goals obtain ⟨a,b,c⟩ := h.intervals
    all_goals try have oi := get_outside_bounds3 X h _ (r3OutsideMembership X h i)
    all_goals try have oj := get_outside_bounds3 X h _ (r3OutsideMembership X h j)
    all_goals try simp only [Sum.inl.injEq,Sum.inr.injEq]
    all_goals
      first
      | exact Fin.ext (by omega)
      | exact (r3OutsideEmb X h).injective e
      | exfalso; omega

#print axioms r3FrozenLabels
end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169

def r3DonorUnitBank (s : Fin 13) : Array (Fin 26) :=
  (#[#[11],#[12,11],#[12,13,11],#[12,13,14,11],#[12,13,14,15,11],#[12,13,14,15,16,11],#[16,17,18,19,20,21,15],#[4],#[5,4],#[5,6,4],#[5,6,7,4],#[5,6,7,8,4],#[6,7,8,9,10,5]] : Array (Array (Fin 26)))[s.val]!

def r3DonorSurvivorBank (s : Fin 13) : Array (Fin 26) :=
  (#[#[12,13,14,15,16,17,18,19,20,21,22,23,24],#[13,14,15,16,17,18,19,20,21,22,23,24],#[14,15,16,17,18,19,20,21,22,23,24],#[15,16,17,18,19,20,21,22,23,24],#[16,17,18,19,20,21,22,23,24],#[17,18,19,20,21,22,23,24],#[22,23,24],#[5,6,7,8,9,10,11],#[6,7,8,9,10,11],#[7,8,9,10,11],#[8,9,10,11],#[9,10,11],#[11]] : Array (Array (Fin 26)))[s.val]!

def r3ExternalBank (s : Fin 13) : Array (Fin 26) :=
  (#[#[0,1,2,3,4,5,6,7,8,9,10,25],#[0,1,2,3,4,5,6,7,8,9,10,25],#[0,1,2,3,4,5,6,7,8,9,10,25],#[0,1,2,3,4,5,6,7,8,9,10,25],#[0,1,2,3,4,5,6,7,8,9,10,25],#[0,1,2,3,4,5,6,7,8,9,10,25],#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,25],#[0,1,2,3],#[0,1,2,3],#[0,1,2,3],#[0,1,2,3],#[0,1,2,3],#[0,1,2,3,4]] : Array (Array (Fin 26)))[s.val]!

def r3ReservedBank (s : Fin 13) : Array (Fin 26) :=
  (#[#[],#[],#[],#[],#[],#[],#[],#[12,13,14,15,16,17,18,19,20,21,22,23,24,25],#[12,13,14,15,16,17,18,19,20,21,22,23,24,25],#[12,13,14,15,16,17,18,19,20,21,22,23,24,25],#[12,13,14,15,16,17,18,19,20,21,22,23,24,25],#[12,13,14,15,16,17,18,19,20,21,22,23,24,25],#[12,13,14,15,16,17,18,19,20,21,22,23,24,25]] : Array (Array (Fin 26)))[s.val]!


abbrev R3NestedBank (s : Fin 13) :=
  (Fin (r3DonorUnitBank s).size ⊕ Fin (r3DonorSurvivorBank s).size) ⊕
    (Fin (r3ExternalBank s).size ⊕ Fin (r3ReservedBank s).size)

def r3BankToReceipt (s : Fin 13) : R3NestedBank s → Fin 26 :=
  Sum.elim (Sum.elim (fun i => (r3DonorUnitBank s)[i.val])
                    (fun i => (r3DonorSurvivorBank s)[i.val]))
           (Sum.elim (fun i => (r3ExternalBank s)[i.val])
                    (fun i => (r3ReservedBank s)[i.val]))

set_option maxHeartbeats 3000000 in
theorem r3BankBijective (s : Fin 13) : Function.Bijective (r3BankToReceipt s) := by
  unfold Function.Bijective Function.Injective Function.Surjective
  fin_cases s <;> decide +kernel

noncomputable def r3NestedBankEquiv (s : Fin 13) : R3NestedBank s ≃ Fin 26 :=
  Equiv.ofBijective (r3BankToReceipt s) (r3BankBijective s)

/-- A banked rank chart may use this exact order (rather than a new chart).
The direction of the equivalence is bank to physical receipt. -/
def r3BankThird (s : Fin 13) (j : R3NestedBank s) : Fin 593 :=
  r3NestedThird s (r3BankToReceipt s j)

def r3BankMiddle (s : Fin 13) (j : R3NestedBank s) : Option ℕ :=
  r3ReceiptMiddleLiteral s (r3BankToReceipt s j)

#print axioms r3BankBijective
#print axioms r3NestedBankEquiv
end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169

theorem r3_bank_sizes (j : Fin 13) :
    let X := r3EmbeddingData j
    X.units.length = (r3DonorUnitBank j).size ∧
    X.survivors.length = (r3DonorSurvivorBank j).size ∧
    X.outside.length = (r3ExternalBank j).size ∧
    X.reserved.length = (r3ReservedBank j).size := by
  fin_cases j <;> decide +kernel

abbrev R3ActualBank (j : Fin 13) :=
  let X := r3EmbeddingData j
  (Fin X.units.length ⊕ Fin X.survivors.length) ⊕
    (Fin X.outside.length ⊕ Fin X.reserved.length)

def r3ActualBankTransport (j : Fin 13) : R3ActualBank j ≃ R3NestedBank j :=
  let h := r3_bank_sizes j
  Equiv.sumCongr (Equiv.sumCongr (finCongr h.1) (finCongr h.2.1))
    (Equiv.sumCongr (finCongr h.2.2.1) (finCongr h.2.2.2))

noncomputable def r3ActualBankEquiv (j : Fin 13) : R3ActualBank j ≃ Fin 26 :=
  (r3ActualBankTransport j).trans (r3NestedBankEquiv j)

#print axioms r3ActualBankEquiv
end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169

/-- Raw middle readback, distinct from the surviving combination coordinate
whose actual middle is expanded by the donor frame. -/
def r3BankActualMiddle (s : Fin 13) : R3ActualBank s → Option ℕ :=
  let X := r3EmbeddingData s
  Sum.elim
    (Sum.elim (fun i : Fin X.units.length => some (X.base+X.units[i.val]))
              (fun _ : Fin X.survivors.length => none))
    (Sum.elim (fun i : Fin X.outside.length => some X.outside[i.val])
              (fun i : Fin X.reserved.length => some (X.succBase+X.reserved[i.val])))

theorem r3BankBind (s : Fin 13) : ∀ j : R3ActualBank s,
    r3BankActualMiddle s j =
      r3ReceiptMiddleLiteral s (r3BankToReceipt s (r3ActualBankTransport s j)) := by
  fin_cases s <;> decide +kernel

theorem r3BankBind_equiv (s : Fin 13) (j : R3ActualBank s) :
    r3BankActualMiddle s j = r3ReceiptMiddleLiteral s (r3ActualBankEquiv s j) :=
  r3BankBind s j

#print axioms r3BankBind_equiv
end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split172
noncomputable section

abbrev R3FrozenReceiverFrame := Fin 40 ⊕ Fin 26 ≃ Fin 66
abbrev R3FrozenSuccessorFrame (j : Fin 13) :=
  let X := r3EmbeddingData j
  Fin X.s ⊕ Fin (66-X.s) ≃ Fin 66
abbrev R3FrozenDonorFrame (j : Fin 13) :=
  let X := r3EmbeddingData j
  Fin (66-X.s) ⊕ Fin 13 ≃ Fin X.m

def r3NestedLiteral (j : Fin 13) (S : R3FrozenSuccessorFrame j)
    (D : R3FrozenReceiverFrame) (E : R3FrozenDonorFrame j) :
    Matrix (Fin 26) (Fin 26) (MvPolynomial (RawVar 593 66) ℂ) :=
  let X := r3EmbeddingData j
  let h := r3_embedding_ok j
  frozenNestedMatrix (r3FrozenLabels X h) S D E (r3UnitsEmb X h)
    (r3SurvivesEmb X h) X.cutoff (r3ActualBankEquiv j)

theorem r3_nested_literal_local (j : Fin 13) (S : R3FrozenSuccessorFrame j)
    (D : R3FrozenReceiverFrame) (E : R3FrozenDonorFrame j)
    (hSD : ∀ u v, outPart S u≠outPart D v) :
    ∃ p : RawVar 593 66 → ℂ, (r3NestedLiteral j S D E).map (eval p)=1 := by
  let X := r3EmbeddingData j
  let h := r3_embedding_ok j
  obtain ⟨p, hp, _, _⟩ := frozen_nested_vandermonde_local
    (r3FrozenLabels X h) S D E (r3UnitsEmb X h) (r3SurvivesEmb X h) X.cutoff
    (r3ActualBankEquiv j) hSD h.m_eq h.cutoff_lo h.cutoff_hi (r3_units_cutoff X h)
  exact ⟨p,hp⟩

/-- The two successor charts are frozen by width before any evaluation. -/
theorem r3SuccessorSize (j : Fin 13) : (r3EmbeddingData j).s≤66 := by
  fin_cases j <;> decide +kernel

def r3SuccessorAtWidth (D : R3FrozenReceiverFrame) (n : ℕ)
    (hn : n≤66) (hcap : 66-n≤40) : Fin n ⊕ Fin (66-n) ≃ Fin 66 :=
  Classical.choose (choose_fixed_successor_frame (b:=66) (s:=n) (t:=40)
    D (Nat.add_sub_of_le hn) hcap)

def r3FixedS (D : R3FrozenReceiverFrame) (j : Fin 13) : R3FrozenSuccessorFrame j :=
  r3SuccessorAtWidth D (r3EmbeddingData j).s (r3SuccessorSize j) (r3_embedding_ok j).width

theorem r3_fixed_disj (D : R3FrozenReceiverFrame) (j : Fin 13)
    (u : Fin (66-(r3EmbeddingData j).s)) (v : Fin 26) :
    outPart (r3FixedS D j) u≠outPart D v :=
  Classical.choose_spec (choose_fixed_successor_frame (b:=66) (s:=(r3EmbeddingData j).s)
    (t:=40) D (Nat.add_sub_of_le (r3SuccessorSize j)) (r3_embedding_ok j).width) u v

theorem r3_chart_shape (j : Fin 13) :
    let X := r3EmbeddingData j
    if X.base=0 then X.m=39 ∧ X.s=40 else X.m=40 ∧ X.s=39 := by
  fin_cases j <;> decide +kernel

def r3FixedE (E0 : Fin 26 ⊕ Fin 13 ≃ Fin 39) (E1 : Fin 27 ⊕ Fin 13 ≃ Fin 40)
    (j : Fin 13) : R3FrozenDonorFrame j :=
  if h : (r3EmbeddingData j).base=0 then
    let h' := if_pos h ▸ r3_chart_shape j
    (by change Fin (66-(r3EmbeddingData j).s) ⊕ Fin 13 ≃ Fin (r3EmbeddingData j).m; rw [h'.1,h'.2]; exact E0)
  else
    let h' := if_neg h ▸ r3_chart_shape j
    (by change Fin (66-(r3EmbeddingData j).s) ⊕ Fin 13 ≃ Fin (r3EmbeddingData j).m; rw [h'.1,h'.2]; exact E1)

#print axioms r3FixedE
#print axioms r3_fixed_disj

#print axioms r3_nested_literal_local
end
end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split159.Pilot RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split172
noncomputable section

def r3BankRawEval (s : Fin 13) (S : R3FrozenSuccessorFrame s)
    (E : R3FrozenDonorFrame s) (x : Params→ℂ) (j : R3ActualBank s) : Coords 66 :=
  let X := r3EmbeddingData s
  let h := r3_embedding_ok s
  fun k => eval x (nestedRow (r3FrozenLabels X h) S E
    (r3UnitsEmb X h) (r3SurvivesEmb X h) X.cutoff j k)

private theorem r3_receiver_labels (s : Fin 13) :
    (r3FrozenLabels (r3EmbeddingData s) (r3_embedding_ok s)).receiver=lab roster 3 := by
  apply Function.Embedding.ext
  intro i
  exact Fin.ext ((roster_number 3 i).symm)

/-- Rank witness columns are evaluated at the actual shared middle tuple, using
the exact receipt column order, without reusing the local witness coordinates. -/
theorem r3_nested_middle_projected (s : Fin 13) (S : R3FrozenSuccessorFrame s)
    (D : R3FrozenReceiverFrame) (E : R3FrozenDonorFrame s) (x : Params→ℂ) (j : Fin 26) :
    vecMul (r3BankRawEval s S E x ((r3ActualBankEquiv s).symm j))
      (literalHeadQuotient (s:=40) (b:=66) D (labels (midRaw x) (lab roster 3))) =
      ((r3NestedLiteral s S D E).map (eval x)).col j := by
  have h := frozen_nested_column
    (r3FrozenLabels (r3EmbeddingData s) (r3_embedding_ok s)) S D E
    (r3UnitsEmb (r3EmbeddingData s) (r3_embedding_ok s))
    (r3SurvivesEmb (r3EmbeddingData s) (r3_embedding_ok s))
    (r3EmbeddingData s).cutoff (r3ActualBankEquiv s) x j
  dsimp only at h
  rw [r3_receiver_labels] at h
  exact h

#print axioms r3_nested_middle_projected
end
end RectangularH3.SmallWide.Split169
