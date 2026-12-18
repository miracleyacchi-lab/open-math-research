import SplitR11RankPack182
import SplitR11Physical182
import SplitR11Frames182
import SplitR3Frames174

namespace RectangularH3.SmallWide.Split182
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split159.Pilot RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split169
open RectangularH3.SmallWide.Split172
open RectangularH3.SmallWide.Split174 (common_Hc_eval)
noncomputable section

def R11Desc.middle : R11Desc → Option ℕ
  | .unit m _ => some m
  | .combo .. => none

def R11Desc.core : R11Desc → Option (ℕ × ℕ)
  | .unit .. => none
  | .combo i _ k _ => some (i,k)

def r11BankCore (s : Fin 11) : R11ActualBank s → Option (ℕ × ℕ) :=
  let X := r11EmbeddingData s
  Sum.elim
    (Sum.elim (fun _ => none)
      (fun i : Fin X.survivors.length => some (if X.base=316 then 8 else 9,X.survivors[i.val])))
    (fun _ => none)

set_option maxHeartbeats 3500000 in
theorem r11_bank_descriptor (s : Fin 11) : ∀ j : R11ActualBank s,
    let i := r11BankToReceipt s (r11ActualBankTransport s j)
    let r := r11PhysicalRow (r11NestedSlots s) i
    (r.middle,r.core,r.third) =
      (r11BankActualMiddle s j,r11BankCore s j,(r11NestedThird s i).val) := by
  fin_cases s <;> decide +kernel

theorem r11_bank_descriptor' (s : Fin 11) (j : R11ActualBank s) :
    let i := r11ActualBankEquiv s j
    let r := r11PhysicalRow (r11NestedSlots s) i
    (r.middle,r.core,r.third) =
      (r11BankActualMiddle s j,r11BankCore s j,(r11NestedThird s i).val) :=
  r11_bank_descriptor s j

theorem r11_nested_physical_third (s : Fin 11) (j : Fin 26) :
    r11PhysicalThird (r11NestedSlots s) j=r11NestedThird s j := by
  have h := r11_bank_descriptor' s ((r11ActualBankEquiv s).symm j)
  dsimp only at h
  rw [Equiv.apply_symm_apply] at h
  exact Fin.ext (congrArg (fun z : Option ℕ × Option (ℕ × ℕ) × ℕ => z.2.2) h)

private theorem r11_mid_unit (E8 : R11E8) (E9 : R11E9) (F : Frames) (x : Params→ℂ)
    (s : Fin 39) (j : Fin 26) (p : Fin 593)
    (hp : (r11PhysicalRow s j).middle=some p.val) :
    r11PhysicalMid E8 E9 F x s j=midRaw x p := by
  let go (r : R11Desc) (h : r.valid) (he : r.middle=some p.val) :
      r11PhysicalMidAt E8 E9 F x r h=midRaw x p := by
    cases r with
    | unit m e => exact congrArg (midRaw x) (Fin.ext (Option.some.inj he))
    | combo i t k e => contradiction
  exact go _ _ hp

private theorem r11_mid_core (E8 : R11E8) (E9 : R11E9) (F : Frames) (x : Params→ℂ)
    (s : Fin 39) (j : Fin 26) (i : ℕ) (k : Fin 13)
    (hc : (r11PhysicalRow s j).core=some (i,k.val)) :
    r11PhysicalMid E8 E9 F x s j=
      (if i=8 then r11Core8 E8 (midRaw x) (Hc F x 9) k
       else r11Core9 E9 (midRaw x) (Hc F x 10) k) := by
  let go (r : R11Desc) (h : r.valid) (hc' : r.core=some (i,k.val)) :
      r11PhysicalMidAt E8 E9 F x r h=
        (if i=8 then r11Core8 E8 (midRaw x) (Hc F x 9) k
         else r11Core9 E9 (midRaw x) (Hc F x 10) k) := by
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
private theorem r11_core_eval (D : R11Frame) (E8 : R11E8) (E9 : R11E9) (x : Params→ℂ)
    (s : Fin 11) (k : Fin 13) :
    let X := r11EmbeddingData s
    let B := r11FrozenLabels X (r11_embedding_ok s)
    let y := midRaw x
    vecMul (coreMask X.cutoff (donorFrame (r11FixedE E8 E9 s)
      (labels y B.donor*literalHeadQuotient (b:=66) (s:=X.s) (r11FixedS D s)
        (labels y B.successor)) k)) (labels y B.donor) =
      if X.base=316 then
        r11Core8 E8 y (Hc (r11Frames D) x 9) k
      else
        r11Core9 E9 y (Hc (r11Frames D) x 10) k := by
  rw [common_Hc_eval (r11Frames D) x 9, common_Hc_eval (r11Frames D) x 10]
  fin_cases s <;> rfl

set_option maxHeartbeats 1200000 in
theorem r11_bank_physical_eval (D : R11Frame) (E8 : R11E8) (E9 : R11E9) (x : Params→ℂ)
    (s : Fin 11) (j : R11ActualBank s) :
    r11BankRawEval s (r11FixedS D s) (r11FixedE E8 E9 s) x j =
      r11PhysicalMid E8 E9 (r11Frames D) x (r11NestedSlots s) (r11ActualBankEquiv s j) := by
  have hb := r11_bank_descriptor' s j
  dsimp only at hb
  have hm := congrArg (fun z : Option ℕ × Option (ℕ × ℕ) × ℕ => z.1) hb
  have hc := congrArg (fun z : Option ℕ × Option (ℕ × ℕ) × ℕ => z.2.1) hb
  dsimp only at hm hc
  let X := r11EmbeddingData s
  let h := r11_embedding_ok s
  let B := r11FrozenLabels X h
  let y := midRaw x
  change (fun k => eval x (nestedRow B (r11FixedS D s) (r11FixedE E8 E9 s)
    (r11UnitsEmb X h) (r11SurvivesEmb X h) X.cutoff j k)) = _
  have hread := eval_nestedRow B (r11FixedS D s) (r11FixedE E8 E9 s)
    (r11UnitsEmb X h) (r11SurvivesEmb X h) X.cutoff y j
  change (fun k => eval x (nestedRow B (r11FixedS D s) (r11FixedE E8 E9 s)
    (r11UnitsEmb X h) (r11SurvivesEmb X h) X.cutoff j k)) = _ at hread
  rw [hread]
  rcases j with (j|j)|(j|j)
  · change vecMul (Pi.single (r11UnitsEmb X h j) 1) (labels y B.donor)=_
    rw [Matrix.single_one_vecMul]
    change y (B.donor (r11UnitsEmb X h j))=_
    exact (r11_mid_unit E8 E9 (r11Frames D) x _ _ (B.donor (r11UnitsEmb X h j)) hm).symm
  · let k := r11SurvivesEmb X h j
    change vecMul (coreMask X.cutoff (donorFrame (r11FixedE E8 E9 s) _ k)) (labels y B.donor)=_
    rw [r11_core_eval D E8 E9 x s k]
    have hh := (r11_mid_core E8 E9 (r11Frames D) x _ _ (if X.base=316 then 8 else 9) k hc).symm
    change (if X.base=316 then r11Core8 E8 (midRaw x) (Hc (r11Frames D) x 9) k else
      r11Core9 E9 (midRaw x) (Hc (r11Frames D) x 10) k)=_
    by_cases h0 : X.base=316
    · rw [if_pos h0]
      simpa only [if_pos h0, if_pos (rfl : (8:ℕ)=8), if_true] using hh
    · rw [if_neg h0]
      simpa only [if_neg h0, if_neg (by decide : (9:ℕ)≠8)] using hh
  · change y (B.ordinary j)=_
    exact (r11_mid_unit E8 E9 (r11Frames D) x _ _ (B.ordinary j) hm).symm
  · change y (B.successor (B.reserved j))=_
    exact (r11_mid_unit E8 E9 (r11Frames D) x _ _ (B.successor (B.reserved j)) hm).symm

theorem r11_nested_physical_eval (D : R11Frame) (E8 : R11E8) (E9 : R11E9) (x : Params→ℂ)
    (s : Fin 11) (j : Fin 26) :
    vecMul (r11PhysicalMid E8 E9 (r11Frames D) x (r11NestedSlots s) j)
      (literalHeadQuotient (s:=40) (b:=66) D (labels (midRaw x) (lab roster 11))) =
      ((r11NestedLiteral s (r11FixedS D s) D (r11FixedE E8 E9 s)).map (eval x)).col j := by
  have h := r11_bank_physical_eval D E8 E9 x s ((r11ActualBankEquiv s).symm j)
  rw [Equiv.apply_symm_apply] at h
  rw [←h]
  exact r11_nested_middle_projected s (r11FixedS D s) D (r11FixedE E8 E9 s) x j

#print axioms r11_bank_descriptor
#print axioms r11_nested_physical_eval
end
end RectangularH3.SmallWide.Split182
