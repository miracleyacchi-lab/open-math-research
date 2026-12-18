import Mathlib.Tactic.FinCases
import Mathlib.Logic.Equiv.Fin.Basic
import SplitFrozenNestedVandermonde172
import SplitFullChart165


namespace RectangularH3.SmallWide.Split169

def r6NestedSlots (s : Fin 11) : Fin 39 := (#[1,2,3,4,26,27,28,29,30,31,32] : Array (Fin 39))[s.val]!

def r6ReceiptMiddleLiteral (s : Fin 11) : Fin 27 → Option ℕ :=
  fun j => ((#[#[some 6,some 7,some 8,some 9,some 10,some 11,some 159,some 158,some 160,some 161,some 162,some 163,some 164,some 165,some 166,some 167,some 168,some 169,some 170,some 171,some 139,none,none,none,none,none,none],#[some 12,some 13,some 14,some 15,some 16,some 17,some 160,some 158,some 159,some 161,some 162,some 163,some 164,some 165,some 166,some 167,some 168,some 169,some 170,some 171,some 140,some 139,none,none,none,none,none],#[some 18,some 19,some 20,some 21,some 22,some 23,some 161,some 158,some 159,some 160,some 162,some 163,some 164,some 165,some 166,some 167,some 168,some 169,some 170,some 171,some 141,some 139,some 140,none,none,none,none],#[some 24,some 25,some 26,some 27,some 28,some 29,some 30,some 162,some 158,some 159,some 160,some 161,some 163,some 164,some 165,some 166,some 167,some 168,some 169,some 170,some 171,some 143,some 139,some 140,some 141,none,none],#[some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 437,some 438,some 439,some 440,some 441,some 442,some 184,none,none,none,none,none,none,none,none,none,none,none,none,none],#[some 443,some 444,some 445,some 446,some 447,some 448,some 449,some 450,some 451,some 452,some 453,some 454,some 455,some 185,some 184,none,none,none,none,none,none,none,none,none,none,none,none],#[some 456,some 457,some 458,some 459,some 460,some 461,some 462,some 463,some 464,some 465,some 466,some 467,some 468,some 186,some 184,some 185,none,none,none,none,none,none,none,none,none,none,none],#[some 469,some 470,some 471,some 472,some 473,some 474,some 475,some 476,some 477,some 478,some 479,some 480,some 481,some 187,some 184,some 185,some 186,none,none,none,none,none,none,none,none,none,none],#[some 482,some 483,some 484,some 485,some 486,some 487,some 488,some 489,some 490,some 491,some 492,some 493,some 494,some 188,some 184,some 185,some 186,some 187,none,none,none,none,none,none,none,none,none],#[some 495,some 496,some 497,some 498,some 499,some 500,some 501,some 502,some 503,some 504,some 505,some 506,some 507,some 189,some 184,some 185,some 186,some 187,some 188,none,none,none,none,none,none,none,none],#[some 508,some 509,some 510,some 511,some 512,some 513,some 514,some 515,some 516,some 517,some 518,some 519,some 520,some 190,some 184,some 185,some 186,some 187,some 188,some 189,none,none,none,none,none,none,none]] : Array (Array (Option ℕ)))[s.val]!)[j.val]!

def r6NestedThird (s : Fin 11) : Fin 27 → Fin 593 :=
  fun j => ((#[#[6,7,8,9,10,11,159,159,159,159,159,159,159,159,159,159,159,159,159,159,139,139,139,139,139,139,139],#[12,13,14,15,16,17,160,160,160,160,160,160,160,160,160,160,160,160,160,160,140,140,140,140,140,140,140],#[18,19,20,21,22,23,161,161,161,161,161,161,161,161,161,161,161,161,161,161,141,141,141,141,141,141,141],#[24,25,26,27,28,29,30,162,162,162,162,162,162,162,162,162,162,162,162,162,162,143,143,143,143,143,143],#[430,431,432,433,434,435,436,437,438,439,440,441,442,184,184,184,184,184,184,184,184,184,184,184,184,184,184],#[443,444,445,446,447,448,449,450,451,452,453,454,455,185,185,185,185,185,185,185,185,185,185,185,185,185,185],#[456,457,458,459,460,461,462,463,464,465,466,467,468,186,186,186,186,186,186,186,186,186,186,186,186,186,186],#[469,470,471,472,473,474,475,476,477,478,479,480,481,187,187,187,187,187,187,187,187,187,187,187,187,187,187],#[482,483,484,485,486,487,488,489,490,491,492,493,494,188,188,188,188,188,188,188,188,188,188,188,188,188,188],#[495,496,497,498,499,500,501,502,503,504,505,506,507,189,189,189,189,189,189,189,189,189,189,189,189,189,189],#[508,509,510,511,512,513,514,515,516,517,518,519,520,190,190,190,190,190,190,190,190,190,190,190,190,190,190]] : Array (Array (Fin 593)))[s.val]!)[j.val]!

end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169

structure R6EmbeddingData where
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

def r6EmbeddingData : Fin 11 → R6EmbeddingData
  | 0 => ⟨40,39,118,158,14,[21],[7,8,9,10,11,12],[6,7,8,9,10,11],[1,0,2,3,4,5,6,7,8,9,10,11,12,13]⟩
  | 1 => ⟨40,39,118,158,14,[21,22],[8,9,10,11,12],[12,13,14,15,16,17],[2,0,1,3,4,5,6,7,8,9,10,11,12,13]⟩
  | 2 => ⟨40,39,118,158,14,[21,22,23],[9,10,11,12],[18,19,20,21,22,23],[3,0,1,2,4,5,6,7,8,9,10,11,12,13]⟩
  | 3 => ⟨40,39,118,158,14,[21,22,23,25],[11,12],[24,25,26,27,28,29,30],[4,0,1,2,3,5,6,7,8,9,10,11,12,13]⟩
  | 4 => ⟨39,40,158,197,26,[26],[0,1,2,3,4,5,6,7,8,9,10,11,12],[430,431,432,433,434,435,436,437,438,439,440,441,442],[]⟩
  | 5 => ⟨39,40,158,197,26,[26,27],[1,2,3,4,5,6,7,8,9,10,11,12],[443,444,445,446,447,448,449,450,451,452,453,454,455],[]⟩
  | 6 => ⟨39,40,158,197,26,[26,27,28],[2,3,4,5,6,7,8,9,10,11,12],[456,457,458,459,460,461,462,463,464,465,466,467,468],[]⟩
  | 7 => ⟨39,40,158,197,26,[26,27,28,29],[3,4,5,6,7,8,9,10,11,12],[469,470,471,472,473,474,475,476,477,478,479,480,481],[]⟩
  | 8 => ⟨39,40,158,197,26,[26,27,28,29,30],[4,5,6,7,8,9,10,11,12],[482,483,484,485,486,487,488,489,490,491,492,493,494],[]⟩
  | 9 => ⟨39,40,158,197,26,[26,27,28,29,30,31],[5,6,7,8,9,10,11,12],[495,496,497,498,499,500,501,502,503,504,505,506,507],[]⟩
  | 10 => ⟨39,40,158,197,26,[26,27,28,29,30,31,32],[6,7,8,9,10,11,12],[508,509,510,511,512,513,514,515,516,517,518,519,520],[]⟩
  | _ => default


/-- Ledger constraints checked once per actual seat, not pairwise across the large label set. -/
structure R6EmbeddingOK (X : R6EmbeddingData) : Prop where
  m_eq : (66-X.s)+13=X.m
  width : 66-X.s ≤ 39
  cutoff_lo : 13 ≤ X.cutoff
  cutoff_hi : X.cutoff ≤ X.m
  bank_sum : (X.units.length+X.survivors.length)+(X.outside.length+X.reserved.length)=27
  phys_bounds : X.base+X.m ≤ 593 ∧ X.succBase+X.s ≤ 593
  intervals :
    (X.base+X.m ≤ X.succBase ∨ X.succBase+X.s ≤ X.base) ∧
    (X.base+X.m ≤ 237 ∨ 276 ≤ X.base) ∧
    (X.succBase+X.s ≤ 237 ∨ 276 ≤ X.succBase)
  units_nd : X.units.Nodup
  survives_nd : X.survivors.Nodup
  outside_nd : X.outside.Nodup
  reserved_nd : X.reserved.Nodup
  units_ok : X.units.all (fun j => (X.cutoff≤j) && (j<X.m))=true
  survives_ok : X.survivors.all (fun j => j<13)=true
  outside_ok : X.outside.all (fun j => (j<593) &&
    ((j<X.base)||(X.base+X.m≤j)) &&
    ((j<X.succBase)||(X.succBase+X.s≤j)) &&
    ((j<237)||(276≤j)))=true
  reserved_ok : X.reserved.all (fun j => j<X.s)=true

set_option maxHeartbeats 3000000 in
theorem r6_embedding_ok (j : Fin 11) : R6EmbeddingOK (r6EmbeddingData j) := by
  fin_cases j <;> constructor <;> decide +kernel

private theorem get_mem_exact6 (L : List ℕ) (j : Fin L.length) : L[j.val] ∈ L :=
  List.getElem_mem j.isLt

def embedList6 (L : List ℕ) (n : ℕ) (hnd : L.Nodup)
    (h : ∀ j ∈ L, j<n) : Fin L.length ↪ Fin n where
  toFun j := ⟨L[j.val],h _ (get_mem_exact6 L j)⟩
  inj' := fun i j he => Fin.ext ((List.getElem_inj hnd).mp (congrArg Fin.val he))

theorem get_units_bounds6 (X : R6EmbeddingData) (h : R6EmbeddingOK X)
    (j : ℕ) (hj : j∈X.units) : X.cutoff≤j ∧ j<X.m := by
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using List.all_eq_true.mp h.units_ok j hj

theorem get_outside_bounds6 (X : R6EmbeddingData) (h : R6EmbeddingOK X)
    (j : ℕ) (hj : j∈X.outside) :
    ((j<593 ∧ (j<X.base ∨ X.base+X.m≤j)) ∧
      (j<X.succBase ∨ X.succBase+X.s≤j)) ∧
      (j<237 ∨ 276≤j) := by
  simpa only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] using List.all_eq_true.mp h.outside_ok j hj

def r6UnitsEmb (X : R6EmbeddingData) (h : R6EmbeddingOK X) : Fin X.units.length ↪ Fin X.m :=
  embedList6 X.units X.m h.units_nd fun j hj => (get_units_bounds6 X h j hj).2

theorem r6_units_cutoff (X : R6EmbeddingData) (h : R6EmbeddingOK X) (j : Fin X.units.length) :
    X.cutoff≤(r6UnitsEmb X h j).val :=
  (get_units_bounds6 X h _ (get_mem_exact6 X.units j)).1

def r6SurvivesEmb (X : R6EmbeddingData) (h : R6EmbeddingOK X) :
    Fin X.survivors.length ↪ Fin 13 :=
  embedList6 X.survivors 13 h.survives_nd fun j hj => by
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp h.survives_ok j hj

def r6ReservedEmb (X : R6EmbeddingData) (h : R6EmbeddingOK X) :
    Fin X.reserved.length ↪ Fin X.s :=
  embedList6 X.reserved X.s h.reserved_nd fun j hj => by
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp h.reserved_ok j hj

def r6OutsideEmb (X : R6EmbeddingData) (h : R6EmbeddingOK X) :
    Fin X.outside.length ↪ Fin 593 :=
  embedList6 X.outside 593 h.outside_nd fun j hj => (get_outside_bounds6 X h j hj).1.1.1

#print axioms r6_embedding_ok
#print axioms r6UnitsEmb
end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169

private def offset593 {n : ℕ} (a : ℕ) (h : a+n≤593) : Fin n ↪ Fin 593 where
  toFun j := ⟨a+j.val, by have := j.isLt; omega⟩
  inj' := by
    intro i j e
    exact Fin.ext (by have e' := congrArg Fin.val e; change a+i.val=a+j.val at e'; omega)

private theorem offset593_val {n : ℕ} (a : ℕ) (h : a+n≤593) (j : Fin n) :
    (offset593 a h j).val=a+j.val := rfl

theorem r6OutsideMembership (X : R6EmbeddingData) (h : R6EmbeddingOK X) (j : Fin X.outside.length) :
    (r6OutsideEmb X h j).val∈X.outside := List.getElem_mem j.isLt

def r6FrozenLabels (X : R6EmbeddingData) (h : R6EmbeddingOK X) :
    RectangularH3.SmallWide.Split172.Labels 593 X.m X.s 39 X.outside.length X.reserved.length where
  donor := offset593 X.base h.phys_bounds.1
  successor := offset593 X.succBase h.phys_bounds.2
  receiver := offset593 237 (by decide)
  ordinary := r6OutsideEmb X h
  reserved := r6ReservedEmb X h
  distinct := by
    rintro (i|(i|(i|i))) (j|(j|(j|j))) e
    all_goals simp only [Sum.elim_inl,Sum.elim_inr] at e
    all_goals have z := congrArg Fin.val e
    all_goals try simp only [offset593_val] at z
    all_goals have hi := i.isLt; have hj := j.isLt
    all_goals obtain ⟨a,b,c⟩ := h.intervals
    all_goals try have oi := get_outside_bounds6 X h _ (r6OutsideMembership X h i)
    all_goals try have oj := get_outside_bounds6 X h _ (r6OutsideMembership X h j)
    all_goals try simp only [Sum.inl.injEq,Sum.inr.injEq]
    all_goals
      first
      | exact Fin.ext (by omega)
      | exact (r6OutsideEmb X h).injective e
      | exfalso; omega

#print axioms r6FrozenLabels
end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169

def r6DonorUnitBank (s : Fin 11) : Array (Fin 27) :=
  (#[#[20],#[21,20],#[21,22,20],#[22,23,24,21],#[13],#[14,13],#[14,15,13],#[14,15,16,13],#[14,15,16,17,13],#[14,15,16,17,18,13],#[14,15,16,17,18,19,13]] : Array (Array (Fin 27)))[s.val]!

def r6DonorSurvivorBank (s : Fin 11) : Array (Fin 27) :=
  (#[#[21,22,23,24,25,26],#[22,23,24,25,26],#[23,24,25,26],#[25,26],#[14,15,16,17,18,19,20,21,22,23,24,25,26],#[15,16,17,18,19,20,21,22,23,24,25,26],#[16,17,18,19,20,21,22,23,24,25,26],#[17,18,19,20,21,22,23,24,25,26],#[18,19,20,21,22,23,24,25,26],#[19,20,21,22,23,24,25,26],#[20,21,22,23,24,25,26]] : Array (Array (Fin 27)))[s.val]!

def r6ExternalBank (s : Fin 11) : Array (Fin 27) :=
  (#[#[0,1,2,3,4,5],#[0,1,2,3,4,5],#[0,1,2,3,4,5],#[0,1,2,3,4,5,6],#[0,1,2,3,4,5,6,7,8,9,10,11,12],#[0,1,2,3,4,5,6,7,8,9,10,11,12],#[0,1,2,3,4,5,6,7,8,9,10,11,12],#[0,1,2,3,4,5,6,7,8,9,10,11,12],#[0,1,2,3,4,5,6,7,8,9,10,11,12],#[0,1,2,3,4,5,6,7,8,9,10,11,12],#[0,1,2,3,4,5,6,7,8,9,10,11,12]] : Array (Array (Fin 27)))[s.val]!

def r6ReservedBank (s : Fin 11) : Array (Fin 27) :=
  (#[#[6,7,8,9,10,11,12,13,14,15,16,17,18,19],#[6,7,8,9,10,11,12,13,14,15,16,17,18,19],#[6,7,8,9,10,11,12,13,14,15,16,17,18,19],#[7,8,9,10,11,12,13,14,15,16,17,18,19,20],#[],#[],#[],#[],#[],#[],#[]] : Array (Array (Fin 27)))[s.val]!


abbrev R6NestedBank (s : Fin 11) :=
  (Fin (r6DonorUnitBank s).size ⊕ Fin (r6DonorSurvivorBank s).size) ⊕
    (Fin (r6ExternalBank s).size ⊕ Fin (r6ReservedBank s).size)

def r6BankToReceipt (s : Fin 11) : R6NestedBank s → Fin 27 :=
  Sum.elim (Sum.elim (fun i => (r6DonorUnitBank s)[i.val])
                    (fun i => (r6DonorSurvivorBank s)[i.val]))
           (Sum.elim (fun i => (r6ExternalBank s)[i.val])
                    (fun i => (r6ReservedBank s)[i.val]))

set_option maxHeartbeats 3000000 in
theorem r6BankBijective (s : Fin 11) : Function.Bijective (r6BankToReceipt s) := by
  unfold Function.Bijective Function.Injective Function.Surjective
  fin_cases s <;> decide +kernel

noncomputable def r6NestedBankEquiv (s : Fin 11) : R6NestedBank s ≃ Fin 27 :=
  Equiv.ofBijective (r6BankToReceipt s) (r6BankBijective s)

/-- A banked rank chart may use this exact order (rather than a new chart).
The direction of the equivalence is bank to physical receipt. -/
def r6BankThird (s : Fin 11) (j : R6NestedBank s) : Fin 593 :=
  r6NestedThird s (r6BankToReceipt s j)

def r6BankMiddle (s : Fin 11) (j : R6NestedBank s) : Option ℕ :=
  r6ReceiptMiddleLiteral s (r6BankToReceipt s j)

#print axioms r6BankBijective
#print axioms r6NestedBankEquiv
end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169

theorem r6_bank_sizes (j : Fin 11) :
    let X := r6EmbeddingData j
    X.units.length = (r6DonorUnitBank j).size ∧
    X.survivors.length = (r6DonorSurvivorBank j).size ∧
    X.outside.length = (r6ExternalBank j).size ∧
    X.reserved.length = (r6ReservedBank j).size := by
  fin_cases j <;> decide +kernel

abbrev R6ActualBank (j : Fin 11) :=
  let X := r6EmbeddingData j
  (Fin X.units.length ⊕ Fin X.survivors.length) ⊕
    (Fin X.outside.length ⊕ Fin X.reserved.length)

def r6ActualBankTransport (j : Fin 11) : R6ActualBank j ≃ R6NestedBank j :=
  let h := r6_bank_sizes j
  Equiv.sumCongr (Equiv.sumCongr (finCongr h.1) (finCongr h.2.1))
    (Equiv.sumCongr (finCongr h.2.2.1) (finCongr h.2.2.2))

noncomputable def r6ActualBankEquiv (j : Fin 11) : R6ActualBank j ≃ Fin 27 :=
  (r6ActualBankTransport j).trans (r6NestedBankEquiv j)

#print axioms r6ActualBankEquiv
end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169

/-- Raw middle readback, distinct from the surviving combination coordinate
whose actual middle is expanded by the donor frame. -/
def r6BankActualMiddle (s : Fin 11) : R6ActualBank s → Option ℕ :=
  let X := r6EmbeddingData s
  Sum.elim
    (Sum.elim (fun i : Fin X.units.length => some (X.base+X.units[i.val]))
              (fun _ : Fin X.survivors.length => none))
    (Sum.elim (fun i : Fin X.outside.length => some X.outside[i.val])
              (fun i : Fin X.reserved.length => some (X.succBase+X.reserved[i.val])))

theorem r6BankBind (s : Fin 11) : ∀ j : R6ActualBank s,
    r6BankActualMiddle s j =
      r6ReceiptMiddleLiteral s (r6BankToReceipt s (r6ActualBankTransport s j)) := by
  fin_cases s <;> decide +kernel

theorem r6BankBind_equiv (s : Fin 11) (j : R6ActualBank s) :
    r6BankActualMiddle s j = r6ReceiptMiddleLiteral s (r6ActualBankEquiv s j) :=
  r6BankBind s j

#print axioms r6BankBind_equiv
end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split172
noncomputable section

abbrev R6FrozenReceiverFrame := Fin 39 ⊕ Fin 27 ≃ Fin 66
abbrev R6FrozenSuccessorFrame (j : Fin 11) :=
  let X := r6EmbeddingData j
  Fin X.s ⊕ Fin (66-X.s) ≃ Fin 66
abbrev R6FrozenDonorFrame (j : Fin 11) :=
  let X := r6EmbeddingData j
  Fin (66-X.s) ⊕ Fin 13 ≃ Fin X.m

def r6NestedLiteral (j : Fin 11) (S : R6FrozenSuccessorFrame j)
    (D : R6FrozenReceiverFrame) (E : R6FrozenDonorFrame j) :
    Matrix (Fin 27) (Fin 27) (MvPolynomial (RawVar 593 66) ℂ) :=
  let X := r6EmbeddingData j
  let h := r6_embedding_ok j
  frozenNestedMatrix (r6FrozenLabels X h) S D E (r6UnitsEmb X h)
    (r6SurvivesEmb X h) X.cutoff (r6ActualBankEquiv j)

theorem r6_nested_literal_local (j : Fin 11) (S : R6FrozenSuccessorFrame j)
    (D : R6FrozenReceiverFrame) (E : R6FrozenDonorFrame j)
    (hSD : ∀ u v, outPart S u≠outPart D v) :
    ∃ p : RawVar 593 66 → ℂ, (r6NestedLiteral j S D E).map (eval p)=1 := by
  let X := r6EmbeddingData j
  let h := r6_embedding_ok j
  obtain ⟨p, hp, _, _⟩ := frozen_nested_vandermonde_local
    (r6FrozenLabels X h) S D E (r6UnitsEmb X h) (r6SurvivesEmb X h) X.cutoff
    (r6ActualBankEquiv j) hSD h.m_eq h.cutoff_lo h.cutoff_hi (r6_units_cutoff X h)
  exact ⟨p,hp⟩

/-- The two successor charts are frozen by width before any evaluation. -/
theorem r6SuccessorSize (j : Fin 11) : (r6EmbeddingData j).s≤66 := by
  fin_cases j <;> decide +kernel

def r6SuccessorAtWidth (D : R6FrozenReceiverFrame) (n : ℕ)
    (hn : n≤66) (hcap : 66-n≤39) : Fin n ⊕ Fin (66-n) ≃ Fin 66 :=
  Classical.choose (choose_fixed_successor_frame (b:=66) (s:=n) (t:=39)
    D (Nat.add_sub_of_le hn) hcap)

def r6FixedS (D : R6FrozenReceiverFrame) (j : Fin 11) : R6FrozenSuccessorFrame j :=
  r6SuccessorAtWidth D (r6EmbeddingData j).s (r6SuccessorSize j) (r6_embedding_ok j).width

theorem r6_fixed_disj (D : R6FrozenReceiverFrame) (j : Fin 11)
    (u : Fin (66-(r6EmbeddingData j).s)) (v : Fin 27) :
    outPart (r6FixedS D j) u≠outPart D v :=
  Classical.choose_spec (choose_fixed_successor_frame (b:=66) (s:=(r6EmbeddingData j).s)
    (t:=39) D (Nat.add_sub_of_le (r6SuccessorSize j)) (r6_embedding_ok j).width) u v

theorem r6_chart_shape (j : Fin 11) :
    let X := r6EmbeddingData j
    if X.base=158 then X.m=39 ∧ X.s=40 else X.m=40 ∧ X.s=39 := by
  fin_cases j <;> decide +kernel

def r6FixedE (E3 : Fin 27 ⊕ Fin 13 ≃ Fin 40) (E4 : Fin 26 ⊕ Fin 13 ≃ Fin 39)
    (j : Fin 11) : R6FrozenDonorFrame j :=
  if h : (r6EmbeddingData j).base=158 then
    let h' := if_pos h ▸ r6_chart_shape j
    (by change Fin (66-(r6EmbeddingData j).s) ⊕ Fin 13 ≃ Fin (r6EmbeddingData j).m; rw [h'.1,h'.2]; exact E4)
  else
    let h' := if_neg h ▸ r6_chart_shape j
    (by change Fin (66-(r6EmbeddingData j).s) ⊕ Fin 13 ≃ Fin (r6EmbeddingData j).m; rw [h'.1,h'.2]; exact E3)

#print axioms r6FixedE
#print axioms r6_fixed_disj

#print axioms r6_nested_literal_local
end
end RectangularH3.SmallWide.Split169


namespace RectangularH3.SmallWide.Split169
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split159.Pilot RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split172
noncomputable section

def r6BankRawEval (s : Fin 11) (S : R6FrozenSuccessorFrame s)
    (E : R6FrozenDonorFrame s) (x : Params→ℂ) (j : R6ActualBank s) : Coords 66 :=
  let X := r6EmbeddingData s
  let h := r6_embedding_ok s
  fun k => eval x (nestedRow (r6FrozenLabels X h) S E
    (r6UnitsEmb X h) (r6SurvivesEmb X h) X.cutoff j k)

private theorem r6_receiver_labels (s : Fin 11) :
    (r6FrozenLabels (r6EmbeddingData s) (r6_embedding_ok s)).receiver=lab roster 6 := by
  apply Function.Embedding.ext
  intro i
  exact Fin.ext ((roster_number 6 i).symm)

/-- Rank witness columns are evaluated at the actual shared middle tuple, using
the exact receipt column order, without reusing the local witness coordinates. -/
theorem r6_nested_middle_projected (s : Fin 11) (S : R6FrozenSuccessorFrame s)
    (D : R6FrozenReceiverFrame) (E : R6FrozenDonorFrame s) (x : Params→ℂ) (j : Fin 27) :
    vecMul (r6BankRawEval s S E x ((r6ActualBankEquiv s).symm j))
      (literalHeadQuotient (s:=39) (b:=66) D (labels (midRaw x) (lab roster 6))) =
      ((r6NestedLiteral s S D E).map (eval x)).col j := by
  have h := frozen_nested_column
    (r6FrozenLabels (r6EmbeddingData s) (r6_embedding_ok s)) S D E
    (r6UnitsEmb (r6EmbeddingData s) (r6_embedding_ok s))
    (r6SurvivesEmb (r6EmbeddingData s) (r6_embedding_ok s))
    (r6EmbeddingData s).cutoff (r6ActualBankEquiv s) x j
  dsimp only at h
  rw [r6_receiver_labels] at h
  exact h

#print axioms r6_nested_middle_projected
end
end RectangularH3.SmallWide.Split169
