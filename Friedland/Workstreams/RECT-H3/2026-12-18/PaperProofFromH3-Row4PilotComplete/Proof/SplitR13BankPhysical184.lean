import SplitR13RankPack184
import SplitR13Physical184
import SplitR13Frames184
import SplitR3Frames174

namespace RectangularH3.SmallWide.Split184
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split159.Pilot RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split169
open RectangularH3.SmallWide.Split172
open RectangularH3.SmallWide.Split174 (common_Hc_eval)
noncomputable section

def R13Desc.middle : R13Desc → Option ℕ
  | .unit m _ => some m
  | .combo .. => none

def R13Desc.core : R13Desc → Option (ℕ × ℕ)
  | .unit .. => none
  | .combo i _ k _ => some (i,k)

def r13BankCore (s : Fin 10) : R13ActualBank s → Option (ℕ × ℕ) :=
  let X := r13EmbeddingData s
  Sum.elim
    (Sum.elim (fun _ => none)
      (fun i : Fin X.survivors.length => some (11,X.survivors[i.val])))
    (fun _ => none)

set_option maxHeartbeats 3500000 in
theorem r13_bank_descriptor (s : Fin 10) : ∀ j : R13ActualBank s,
    let i := r13BankToReceipt s (r13ActualBankTransport s j)
    let r := r13PhysicalRow (r13NestedSlots s) i
    (r.middle,r.core,r.third) =
      (r13BankActualMiddle s j,r13BankCore s j,(r13NestedThird s i).val) := by
  fin_cases s <;> decide +kernel

theorem r13_bank_descriptor' (s : Fin 10) (j : R13ActualBank s) :
    let i := r13ActualBankEquiv s j
    let r := r13PhysicalRow (r13NestedSlots s) i
    (r.middle,r.core,r.third) =
      (r13BankActualMiddle s j,r13BankCore s j,(r13NestedThird s i).val) :=
  r13_bank_descriptor s j

theorem r13_nested_physical_third (s : Fin 10) (j : Fin 26) :
    r13PhysicalThird (r13NestedSlots s) j=r13NestedThird s j := by
  have h := r13_bank_descriptor' s ((r13ActualBankEquiv s).symm j)
  dsimp only at h
  rw [Equiv.apply_symm_apply] at h
  exact Fin.ext (congrArg (fun z : Option ℕ × Option (ℕ × ℕ) × ℕ => z.2.2) h)

private theorem r13_mid_unit (E11 : R13E11) (F : Frames) (x : Params→ℂ)
    (s : Fin 39) (j : Fin 26) (p : Fin 593)
    (hp : (r13PhysicalRow s j).middle=some p.val) :
    r13PhysicalMid E11 F x s j=midRaw x p := by
  let go (r : R13Desc) (h : r.valid) (he : r.middle=some p.val) :
      r13PhysicalMidAt E11 F x r h=midRaw x p := by
    cases r with
    | unit m e => exact congrArg (midRaw x) (Fin.ext (Option.some.inj he))
    | combo i t k e => contradiction
  exact go _ _ hp

private theorem r13_mid_core (E11 : R13E11) (F : Frames) (x : Params→ℂ)
    (s : Fin 39) (j : Fin 26) (i : ℕ) (k : Fin 13)
    (hc : (r13PhysicalRow s j).core=some (i,k.val)) :
    r13PhysicalMid E11 F x s j=
      r13Core11 E11 (midRaw x) (Hc F x 12) k := by
  let go (r : R13Desc) (h : r.valid) (hc' : r.core=some (i,k.val)) :
      r13PhysicalMidAt E11 F x r h=
        r13Core11 E11 (midRaw x) (Hc F x 12) k := by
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
private theorem r13_core_eval (D : R13Frame) (E11 : R13E11) (x : Params→ℂ)
    (s : Fin 10) (k : Fin 13) :
    let X := r13EmbeddingData s
    let B := r13FrozenLabels X (r13_embedding_ok s)
    let y := midRaw x
    vecMul (coreMask X.cutoff (donorFrame (r13FixedE E11 s)
      (labels y B.donor*literalHeadQuotient (b:=66) (s:=X.s) (r13FixedS D s)
        (labels y B.successor)) k)) (labels y B.donor) =
      r13Core11 E11 y (Hc (r13Frames D) x 12) k := by
  rw [common_Hc_eval (r13Frames D) x 12]
  fin_cases s <;> rfl

set_option maxHeartbeats 1200000 in
theorem r13_bank_physical_eval (D : R13Frame) (E11 : R13E11) (x : Params→ℂ)
    (s : Fin 10) (j : R13ActualBank s) :
    r13BankRawEval s (r13FixedS D s) (r13FixedE E11 s) x j =
      r13PhysicalMid E11 (r13Frames D) x (r13NestedSlots s) (r13ActualBankEquiv s j) := by
  have hb := r13_bank_descriptor' s j
  dsimp only at hb
  have hm := congrArg (fun z : Option ℕ × Option (ℕ × ℕ) × ℕ => z.1) hb
  have hc := congrArg (fun z : Option ℕ × Option (ℕ × ℕ) × ℕ => z.2.1) hb
  dsimp only at hm hc
  let X := r13EmbeddingData s
  let h := r13_embedding_ok s
  let B := r13FrozenLabels X h
  let y := midRaw x
  change (fun k => eval x (nestedRow B (r13FixedS D s) (r13FixedE E11 s)
    (r13UnitsEmb X h) (r13SurvivesEmb X h) X.cutoff j k)) = _
  have hread := eval_nestedRow B (r13FixedS D s) (r13FixedE E11 s)
    (r13UnitsEmb X h) (r13SurvivesEmb X h) X.cutoff y j
  change (fun k => eval x (nestedRow B (r13FixedS D s) (r13FixedE E11 s)
    (r13UnitsEmb X h) (r13SurvivesEmb X h) X.cutoff j k)) = _ at hread
  rw [hread]
  rcases j with (j|j)|(j|j)
  · change vecMul (Pi.single (r13UnitsEmb X h j) 1) (labels y B.donor)=_
    rw [Matrix.single_one_vecMul]
    change y (B.donor (r13UnitsEmb X h j))=_
    exact (r13_mid_unit E11 (r13Frames D) x _ _ (B.donor (r13UnitsEmb X h j)) hm).symm
  · let k := r13SurvivesEmb X h j
    change vecMul (coreMask X.cutoff (donorFrame (r13FixedE E11 s) _ k)) (labels y B.donor)=_
    rw [r13_core_eval D E11 x s k]
    exact (r13_mid_core E11 (r13Frames D) x _ _ 11 k hc).symm
  · change y (B.ordinary j)=_
    exact (r13_mid_unit E11 (r13Frames D) x _ _ (B.ordinary j) hm).symm
  · change y (B.successor (B.reserved j))=_
    exact (r13_mid_unit E11 (r13Frames D) x _ _ (B.successor (B.reserved j)) hm).symm

theorem r13_nested_physical_eval (D : R13Frame) (E11 : R13E11) (x : Params→ℂ)
    (s : Fin 10) (j : Fin 26) :
    vecMul (r13PhysicalMid E11 (r13Frames D) x (r13NestedSlots s) j)
      (literalHeadQuotient (s:=40) (b:=66) D (labels (midRaw x) (lab roster 13))) =
      ((r13NestedLiteral s (r13FixedS D s) D (r13FixedE E11 s)).map (eval x)).col j := by
  have h := r13_bank_physical_eval D E11 x s ((r13ActualBankEquiv s).symm j)
  rw [Equiv.apply_symm_apply] at h
  rw [←h]
  exact r13_nested_middle_projected s (r13FixedS D s) D (r13FixedE E11 s) x j

#print axioms r13_bank_descriptor
#print axioms r13_nested_physical_eval
end
end RectangularH3.SmallWide.Split184
