import SplitR3RankPack174
import SplitR3Physical174
import SplitR3Frames174

namespace RectangularH3.SmallWide.Split174
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split159.Pilot RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split169
open RectangularH3.SmallWide.Split172
noncomputable section

def R3Desc.middle : R3Desc → Option ℕ
  | .unit m _ => some m
  | .combo .. => none

def R3Desc.core : R3Desc → Option (ℕ × ℕ)
  | .unit .. => none
  | .combo i _ k _ => some (i,k)

def r3BankCore (s : Fin 13) : R3ActualBank s → Option (ℕ × ℕ) :=
  let X := r3EmbeddingData s
  Sum.elim
    (Sum.elim (fun _ => none)
      (fun i : Fin X.survivors.length => some (if X.base=0 then 0 else 1,X.survivors[i.val])))
    (fun _ => none)

set_option maxHeartbeats 3500000 in
theorem r3_bank_descriptor (s : Fin 13) : ∀ j : R3ActualBank s,
    let i := r3BankToReceipt s (r3ActualBankTransport s j)
    let r := r3PhysicalRow (r3NestedSlots s) i
    (r.middle,r.core,r.third) =
      (r3BankActualMiddle s j,r3BankCore s j,(r3NestedThird s i).val) := by
  fin_cases s <;> decide +kernel

theorem r3_bank_descriptor' (s : Fin 13) (j : R3ActualBank s) :
    let i := r3ActualBankEquiv s j
    let r := r3PhysicalRow (r3NestedSlots s) i
    (r.middle,r.core,r.third) =
      (r3BankActualMiddle s j,r3BankCore s j,(r3NestedThird s i).val) :=
  r3_bank_descriptor s j

theorem r3_nested_physical_third (s : Fin 13) (j : Fin 26) :
    r3PhysicalThird (r3NestedSlots s) j=r3NestedThird s j := by
  have h := r3_bank_descriptor' s ((r3ActualBankEquiv s).symm j)
  dsimp only at h
  rw [Equiv.apply_symm_apply] at h
  exact Fin.ext (congrArg (fun z : Option ℕ × Option (ℕ × ℕ) × ℕ => z.2.2) h)

private theorem r3_mid_unit (E0 : R3E0) (E1 : R3E1) (F : Frames) (x : Params→ℂ)
    (s : Fin 39) (j : Fin 26) (p : Fin 593)
    (hp : (r3PhysicalRow s j).middle=some p.val) :
    r3PhysicalMid E0 E1 F x s j=midRaw x p := by
  let go (r : R3Desc) (h : r.valid) (he : r.middle=some p.val) :
      r3PhysicalMidAt E0 E1 F x r h=midRaw x p := by
    cases r with
    | unit m e => exact congrArg (midRaw x) (Fin.ext (Option.some.inj he))
    | combo i t k e => contradiction
  exact go _ _ hp

private theorem r3_mid_core (E0 : R3E0) (E1 : R3E1) (F : Frames) (x : Params→ℂ)
    (s : Fin 39) (j : Fin 26) (i : ℕ) (k : Fin 13)
    (hc : (r3PhysicalRow s j).core=some (i,k.val)) :
    r3PhysicalMid E0 E1 F x s j=
      (if i=0 then r3Core0 E0 (midRaw x) (Hc F x 1) k
       else r3Core1 E1 (midRaw x) (Hc F x 2) k) := by
  let go (r : R3Desc) (h : r.valid) (hc' : r.core=some (i,k.val)) :
      r3PhysicalMidAt E0 E1 F x r h=
        (if i=0 then r3Core0 E0 (midRaw x) (Hc F x 1) k
         else r3Core1 E1 (midRaw x) (Hc F x 2) k) := by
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
private theorem r3_core_eval (D : R3Frame) (E0 : R3E0) (E1 : R3E1) (x : Params→ℂ)
    (s : Fin 13) (k : Fin 13) :
    let X := r3EmbeddingData s
    let B := r3FrozenLabels X (r3_embedding_ok s)
    let y := midRaw x
    vecMul (coreMask X.cutoff (donorFrame (r3FixedE E0 E1 s)
      (labels y B.donor*literalHeadQuotient (b:=66) (s:=X.s) (r3FixedS D s)
        (labels y B.successor)) k)) (labels y B.donor) =
      if X.base=0 then
        r3Core0 E0 y (Hc (r3Frames D) x 1) k
      else
        r3Core1 E1 y (Hc (r3Frames D) x 2) k := by
  rw [common_Hc_eval (r3Frames D) x 1, common_Hc_eval (r3Frames D) x 2]
  fin_cases s <;> rfl

set_option maxHeartbeats 1200000 in
theorem r3_bank_physical_eval (D : R3Frame) (E0 : R3E0) (E1 : R3E1) (x : Params→ℂ)
    (s : Fin 13) (j : R3ActualBank s) :
    r3BankRawEval s (r3FixedS D s) (r3FixedE E0 E1 s) x j =
      r3PhysicalMid E0 E1 (r3Frames D) x (r3NestedSlots s) (r3ActualBankEquiv s j) := by
  have hb := r3_bank_descriptor' s j
  dsimp only at hb
  have hm := congrArg (fun z : Option ℕ × Option (ℕ × ℕ) × ℕ => z.1) hb
  have hc := congrArg (fun z : Option ℕ × Option (ℕ × ℕ) × ℕ => z.2.1) hb
  dsimp only at hm hc
  let X := r3EmbeddingData s
  let h := r3_embedding_ok s
  let B := r3FrozenLabels X h
  let y := midRaw x
  change (fun k => eval x (nestedRow B (r3FixedS D s) (r3FixedE E0 E1 s)
    (r3UnitsEmb X h) (r3SurvivesEmb X h) X.cutoff j k)) = _
  have hread := eval_nestedRow B (r3FixedS D s) (r3FixedE E0 E1 s)
    (r3UnitsEmb X h) (r3SurvivesEmb X h) X.cutoff y j
  change (fun k => eval x (nestedRow B (r3FixedS D s) (r3FixedE E0 E1 s)
    (r3UnitsEmb X h) (r3SurvivesEmb X h) X.cutoff j k)) = _ at hread
  rw [hread]
  rcases j with (j|j)|(j|j)
  · change vecMul (Pi.single (r3UnitsEmb X h j) 1) (labels y B.donor)=_
    rw [Matrix.single_one_vecMul]
    change y (B.donor (r3UnitsEmb X h j))=_
    exact (r3_mid_unit E0 E1 (r3Frames D) x _ _ (B.donor (r3UnitsEmb X h j)) hm).symm
  · let k := r3SurvivesEmb X h j
    change vecMul (coreMask X.cutoff (donorFrame (r3FixedE E0 E1 s) _ k)) (labels y B.donor)=_
    rw [r3_core_eval D E0 E1 x s k]
    have hh := (r3_mid_core E0 E1 (r3Frames D) x _ _ (if X.base=0 then 0 else 1) k hc).symm
    change (if X.base=0 then r3Core0 E0 (midRaw x) (Hc (r3Frames D) x 1) k else
      r3Core1 E1 (midRaw x) (Hc (r3Frames D) x 2) k)=_
    by_cases h0 : X.base=0
    · rw [if_pos h0]
      simpa only [if_pos h0, if_pos (rfl : (0:ℕ)=0), if_true] using hh
    · rw [if_neg h0]
      simpa only [if_neg h0, if_neg (by decide : (1:ℕ)≠0)] using hh
  · change y (B.ordinary j)=_
    exact (r3_mid_unit E0 E1 (r3Frames D) x _ _ (B.ordinary j) hm).symm
  · change y (B.successor (B.reserved j))=_
    exact (r3_mid_unit E0 E1 (r3Frames D) x _ _ (B.successor (B.reserved j)) hm).symm

theorem r3_nested_physical_eval (D : R3Frame) (E0 : R3E0) (E1 : R3E1) (x : Params→ℂ)
    (s : Fin 13) (j : Fin 26) :
    vecMul (r3PhysicalMid E0 E1 (r3Frames D) x (r3NestedSlots s) j)
      (literalHeadQuotient (s:=40) (b:=66) D (labels (midRaw x) (lab roster 3))) =
      ((r3NestedLiteral s (r3FixedS D s) D (r3FixedE E0 E1 s)).map (eval x)).col j := by
  have h := r3_bank_physical_eval D E0 E1 x s ((r3ActualBankEquiv s).symm j)
  rw [Equiv.apply_symm_apply] at h
  rw [←h]
  exact r3_nested_middle_projected s (r3FixedS D s) D (r3FixedE E0 E1 s) x j

#print axioms r3_bank_descriptor
#print axioms r3_nested_physical_eval
end
end RectangularH3.SmallWide.Split174
