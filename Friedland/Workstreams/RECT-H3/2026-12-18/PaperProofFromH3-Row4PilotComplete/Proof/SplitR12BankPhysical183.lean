import SplitR12RankPack183
import SplitR12Physical183
import SplitR12Frames183
import SplitR3Frames174

namespace RectangularH3.SmallWide.Split183
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split159.Pilot RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split169
open RectangularH3.SmallWide.Split172
open RectangularH3.SmallWide.Split174 (common_Hc_eval)
noncomputable section

def R12Desc.middle : R12Desc → Option ℕ
  | .unit m _ => some m
  | .combo .. => none

def R12Desc.core : R12Desc → Option (ℕ × ℕ)
  | .unit .. => none
  | .combo i _ k _ => some (i,k)

def r12BankCore (s : Fin 16) : R12ActualBank s → Option (ℕ × ℕ) :=
  let X := r12EmbeddingData s
  Sum.elim
    (Sum.elim (fun _ => none)
      (fun i : Fin X.survivors.length => some (if X.base=355 then 9 else 10,X.survivors[i.val])))
    (fun _ => none)

set_option maxHeartbeats 3500000 in
theorem r12_bank_descriptor (s : Fin 16) : ∀ j : R12ActualBank s,
    let i := r12BankToReceipt s (r12ActualBankTransport s j)
    let r := r12PhysicalRow (r12NestedSlots s) i
    (r.middle,r.core,r.third) =
      (r12BankActualMiddle s j,r12BankCore s j,(r12NestedThird s i).val) := by
  fin_cases s <;> decide +kernel

theorem r12_bank_descriptor' (s : Fin 16) (j : R12ActualBank s) :
    let i := r12ActualBankEquiv s j
    let r := r12PhysicalRow (r12NestedSlots s) i
    (r.middle,r.core,r.third) =
      (r12BankActualMiddle s j,r12BankCore s j,(r12NestedThird s i).val) :=
  r12_bank_descriptor s j

theorem r12_nested_physical_third (s : Fin 16) (j : Fin 27) :
    r12PhysicalThird (r12NestedSlots s) j=r12NestedThird s j := by
  have h := r12_bank_descriptor' s ((r12ActualBankEquiv s).symm j)
  dsimp only at h
  rw [Equiv.apply_symm_apply] at h
  exact Fin.ext (congrArg (fun z : Option ℕ × Option (ℕ × ℕ) × ℕ => z.2.2) h)

private theorem r12_mid_unit (E9 : R12E9) (E10 : R12E10) (F : Frames) (x : Params→ℂ)
    (s : Fin 39) (j : Fin 27) (p : Fin 593)
    (hp : (r12PhysicalRow s j).middle=some p.val) :
    r12PhysicalMid E9 E10 F x s j=midRaw x p := by
  let go (r : R12Desc) (h : r.valid) (he : r.middle=some p.val) :
      r12PhysicalMidAt E9 E10 F x r h=midRaw x p := by
    cases r with
    | unit m e => exact congrArg (midRaw x) (Fin.ext (Option.some.inj he))
    | combo i t k e => contradiction
  exact go _ _ hp

private theorem r12_mid_core (E9 : R12E9) (E10 : R12E10) (F : Frames) (x : Params→ℂ)
    (s : Fin 39) (j : Fin 27) (i : ℕ) (k : Fin 13)
    (hc : (r12PhysicalRow s j).core=some (i,k.val)) :
    r12PhysicalMid E9 E10 F x s j=
      (if i=9 then r12Core9 E9 (midRaw x) (Hc F x 10) k
       else r12Core10 E10 (midRaw x) (Hc F x 11) k) := by
  let go (r : R12Desc) (h : r.valid) (hc' : r.core=some (i,k.val)) :
      r12PhysicalMidAt E9 E10 F x r h=
        (if i=9 then r12Core9 E9 (midRaw x) (Hc F x 10) k
         else r12Core10 E10 (midRaw x) (Hc F x 11) k) := by
    cases r with
    | unit m e => contradiction
    | combo i' t k' e =>
      have he : (i',k')=(i,k.val) := Option.some.inj hc'
      have hi := congrArg Prod.fst he
      have hk := congrArg Prod.snd he
      change i'=i at hi
      change k'=k.val at hk
      subst i'
      subst k'
      rfl
  exact go _ _ hc

set_option maxHeartbeats 1200000 in
private theorem r12_core_eval (D : R12Frame) (E9 : R12E9) (E10 : R12E10) (x : Params→ℂ)
    (s : Fin 16) (k : Fin 13) :
    let X := r12EmbeddingData s
    let B := r12FrozenLabels X (r12_embedding_ok s)
    let y := midRaw x
    vecMul (coreMask X.cutoff (donorFrame (r12FixedE E9 E10 s)
      (labels y B.donor*literalHeadQuotient (b:=66) (s:=X.s) (r12FixedS D s)
        (labels y B.successor)) k)) (labels y B.donor) =
      if X.base=355 then
        r12Core9 E9 y (Hc (r12Frames D) x 10) k
      else
        r12Core10 E10 y (Hc (r12Frames D) x 11) k := by
  rw [common_Hc_eval (r12Frames D) x 10, common_Hc_eval (r12Frames D) x 11]
  fin_cases s <;> rfl

set_option maxHeartbeats 1200000 in
theorem r12_bank_physical_eval (D : R12Frame) (E9 : R12E9) (E10 : R12E10) (x : Params→ℂ)
    (s : Fin 16) (j : R12ActualBank s) :
    r12BankRawEval s (r12FixedS D s) (r12FixedE E9 E10 s) x j =
      r12PhysicalMid E9 E10 (r12Frames D) x (r12NestedSlots s) (r12ActualBankEquiv s j) := by
  have hb := r12_bank_descriptor' s j
  dsimp only at hb
  have hm := congrArg (fun z : Option ℕ × Option (ℕ × ℕ) × ℕ => z.1) hb
  have hc := congrArg (fun z : Option ℕ × Option (ℕ × ℕ) × ℕ => z.2.1) hb
  dsimp only at hm hc
  let X := r12EmbeddingData s
  let h := r12_embedding_ok s
  let B := r12FrozenLabels X h
  let y := midRaw x
  change (fun k => eval x (nestedRow B (r12FixedS D s) (r12FixedE E9 E10 s)
    (r12UnitsEmb X h) (r12SurvivesEmb X h) X.cutoff j k)) = _
  have hread := eval_nestedRow B (r12FixedS D s) (r12FixedE E9 E10 s)
    (r12UnitsEmb X h) (r12SurvivesEmb X h) X.cutoff y j
  change (fun k => eval x (nestedRow B (r12FixedS D s) (r12FixedE E9 E10 s)
    (r12UnitsEmb X h) (r12SurvivesEmb X h) X.cutoff j k)) = _ at hread
  rw [hread]
  rcases j with (j|j)|(j|j)
  · change vecMul (Pi.single (r12UnitsEmb X h j) 1) (labels y B.donor)=_
    rw [Matrix.single_one_vecMul]
    change y (B.donor (r12UnitsEmb X h j))=_
    exact (r12_mid_unit E9 E10 (r12Frames D) x _ _ (B.donor (r12UnitsEmb X h j)) hm).symm
  · let k := r12SurvivesEmb X h j
    change vecMul (coreMask X.cutoff (donorFrame (r12FixedE E9 E10 s) _ k)) (labels y B.donor)=_
    rw [r12_core_eval D E9 E10 x s k]
    have hh := (r12_mid_core E9 E10 (r12Frames D) x _ _ (if X.base=355 then 9 else 10) k hc).symm
    change (if X.base=355 then r12Core9 E9 (midRaw x) (Hc (r12Frames D) x 10) k else
      r12Core10 E10 (midRaw x) (Hc (r12Frames D) x 11) k)=_
    by_cases h0 : X.base=355
    · rw [if_pos h0]
      simpa only [if_pos h0, if_pos (rfl : (9:ℕ)=9), if_true] using hh
    · rw [if_neg h0]
      simpa only [if_neg h0, if_neg (by decide : (10:ℕ)≠9)] using hh
  · change y (B.ordinary j)=_
    exact (r12_mid_unit E9 E10 (r12Frames D) x _ _ (B.ordinary j) hm).symm
  · change y (B.successor (B.reserved j))=_
    exact (r12_mid_unit E9 E10 (r12Frames D) x _ _ (B.successor (B.reserved j)) hm).symm

theorem r12_nested_physical_eval (D : R12Frame) (E9 : R12E9) (E10 : R12E10) (x : Params→ℂ)
    (s : Fin 16) (j : Fin 27) :
    vecMul (r12PhysicalMid E9 E10 (r12Frames D) x (r12NestedSlots s) j)
      (literalHeadQuotient (s:=39) (b:=66) D (labels (midRaw x) (lab roster 12))) =
      ((r12NestedLiteral s (r12FixedS D s) D (r12FixedE E9 E10 s)).map (eval x)).col j := by
  have h := r12_bank_physical_eval D E9 E10 x s ((r12ActualBankEquiv s).symm j)
  rw [Equiv.apply_symm_apply] at h
  rw [←h]
  exact r12_nested_middle_projected s (r12FixedS D s) D (r12FixedE E9 E10 s) x j

#print axioms r12_bank_descriptor
#print axioms r12_nested_physical_eval
end
end RectangularH3.SmallWide.Split183
