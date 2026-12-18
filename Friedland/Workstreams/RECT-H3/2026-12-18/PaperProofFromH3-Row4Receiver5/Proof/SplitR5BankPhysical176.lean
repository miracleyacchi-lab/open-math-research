import SplitR5RankPack176
import SplitR5Physical176
import SplitR5Frames176
import SplitR3Frames174

namespace RectangularH3.SmallWide.Split176
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split159.Pilot RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split169
open RectangularH3.SmallWide.Split172
open RectangularH3.SmallWide.Split174 (common_Hc_eval)
noncomputable section

def R5Desc.middle : R5Desc → Option ℕ
  | .unit m _ => some m
  | .combo .. => none

def R5Desc.core : R5Desc → Option (ℕ × ℕ)
  | .unit .. => none
  | .combo i _ k _ => some (i,k)

def r5BankCore (s : Fin 14) : R5ActualBank s → Option (ℕ × ℕ) :=
  let X := r5EmbeddingData s
  Sum.elim
    (Sum.elim (fun _ => none)
      (fun i : Fin X.survivors.length => some (if X.base=79 then 2 else 3,X.survivors[i.val])))
    (fun _ => none)

set_option maxHeartbeats 3500000 in
theorem r5_bank_descriptor (s : Fin 14) : ∀ j : R5ActualBank s,
    let i := r5BankToReceipt s (r5ActualBankTransport s j)
    let r := r5PhysicalRow (r5NestedSlots s) i
    (r.middle,r.core,r.third) =
      (r5BankActualMiddle s j,r5BankCore s j,(r5NestedThird s i).val) := by
  fin_cases s <;> decide +kernel

theorem r5_bank_descriptor' (s : Fin 14) (j : R5ActualBank s) :
    let i := r5ActualBankEquiv s j
    let r := r5PhysicalRow (r5NestedSlots s) i
    (r.middle,r.core,r.third) =
      (r5BankActualMiddle s j,r5BankCore s j,(r5NestedThird s i).val) :=
  r5_bank_descriptor s j

theorem r5_nested_physical_third (s : Fin 14) (j : Fin 26) :
    r5PhysicalThird (r5NestedSlots s) j=r5NestedThird s j := by
  have h := r5_bank_descriptor' s ((r5ActualBankEquiv s).symm j)
  dsimp only at h
  rw [Equiv.apply_symm_apply] at h
  exact Fin.ext (congrArg (fun z : Option ℕ × Option (ℕ × ℕ) × ℕ => z.2.2) h)

private theorem r5_mid_unit (E2 : R5E2) (E3 : R5E3) (F : Frames) (x : Params→ℂ)
    (s : Fin 39) (j : Fin 26) (p : Fin 593)
    (hp : (r5PhysicalRow s j).middle=some p.val) :
    r5PhysicalMid E2 E3 F x s j=midRaw x p := by
  let go (r : R5Desc) (h : r.valid) (he : r.middle=some p.val) :
      r5PhysicalMidAt E2 E3 F x r h=midRaw x p := by
    cases r with
    | unit m e => exact congrArg (midRaw x) (Fin.ext (Option.some.inj he))
    | combo i t k e => contradiction
  exact go _ _ hp

private theorem r5_mid_core (E2 : R5E2) (E3 : R5E3) (F : Frames) (x : Params→ℂ)
    (s : Fin 39) (j : Fin 26) (i : ℕ) (k : Fin 13)
    (hc : (r5PhysicalRow s j).core=some (i,k.val)) :
    r5PhysicalMid E2 E3 F x s j=
      (if i=2 then r5Core2 E2 (midRaw x) (Hc F x 3) k
       else r5Core3 E3 (midRaw x) (Hc F x 4) k) := by
  let go (r : R5Desc) (h : r.valid) (hc' : r.core=some (i,k.val)) :
      r5PhysicalMidAt E2 E3 F x r h=
        (if i=2 then r5Core2 E2 (midRaw x) (Hc F x 3) k
         else r5Core3 E3 (midRaw x) (Hc F x 4) k) := by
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
private theorem r5_core_eval (D : R5Frame) (E2 : R5E2) (E3 : R5E3) (x : Params→ℂ)
    (s : Fin 14) (k : Fin 13) :
    let X := r5EmbeddingData s
    let B := r5FrozenLabels X (r5_embedding_ok s)
    let y := midRaw x
    vecMul (coreMask X.cutoff (donorFrame (r5FixedE E2 E3 s)
      (labels y B.donor*literalHeadQuotient (b:=66) (s:=X.s) (r5FixedS D s)
        (labels y B.successor)) k)) (labels y B.donor) =
      if X.base=79 then
        r5Core2 E2 y (Hc (r5Frames D) x 3) k
      else
        r5Core3 E3 y (Hc (r5Frames D) x 4) k := by
  rw [common_Hc_eval (r5Frames D) x 3, common_Hc_eval (r5Frames D) x 4]
  fin_cases s <;> rfl

set_option maxHeartbeats 1200000 in
theorem r5_bank_physical_eval (D : R5Frame) (E2 : R5E2) (E3 : R5E3) (x : Params→ℂ)
    (s : Fin 14) (j : R5ActualBank s) :
    r5BankRawEval s (r5FixedS D s) (r5FixedE E2 E3 s) x j =
      r5PhysicalMid E2 E3 (r5Frames D) x (r5NestedSlots s) (r5ActualBankEquiv s j) := by
  have hb := r5_bank_descriptor' s j
  dsimp only at hb
  have hm := congrArg (fun z : Option ℕ × Option (ℕ × ℕ) × ℕ => z.1) hb
  have hc := congrArg (fun z : Option ℕ × Option (ℕ × ℕ) × ℕ => z.2.1) hb
  dsimp only at hm hc
  let X := r5EmbeddingData s
  let h := r5_embedding_ok s
  let B := r5FrozenLabels X h
  let y := midRaw x
  change (fun k => eval x (nestedRow B (r5FixedS D s) (r5FixedE E2 E3 s)
    (r5UnitsEmb X h) (r5SurvivesEmb X h) X.cutoff j k)) = _
  have hread := eval_nestedRow B (r5FixedS D s) (r5FixedE E2 E3 s)
    (r5UnitsEmb X h) (r5SurvivesEmb X h) X.cutoff y j
  change (fun k => eval x (nestedRow B (r5FixedS D s) (r5FixedE E2 E3 s)
    (r5UnitsEmb X h) (r5SurvivesEmb X h) X.cutoff j k)) = _ at hread
  rw [hread]
  rcases j with (j|j)|(j|j)
  · change vecMul (Pi.single (r5UnitsEmb X h j) 1) (labels y B.donor)=_
    rw [Matrix.single_one_vecMul]
    change y (B.donor (r5UnitsEmb X h j))=_
    exact (r5_mid_unit E2 E3 (r5Frames D) x _ _ (B.donor (r5UnitsEmb X h j)) hm).symm
  · let k := r5SurvivesEmb X h j
    change vecMul (coreMask X.cutoff (donorFrame (r5FixedE E2 E3 s) _ k)) (labels y B.donor)=_
    rw [r5_core_eval D E2 E3 x s k]
    have hh := (r5_mid_core E2 E3 (r5Frames D) x _ _ (if X.base=79 then 2 else 3) k hc).symm
    change (if X.base=79 then r5Core2 E2 (midRaw x) (Hc (r5Frames D) x 3) k else
      r5Core3 E3 (midRaw x) (Hc (r5Frames D) x 4) k)=_
    by_cases h0 : X.base=79
    · rw [if_pos h0]
      simpa only [if_pos h0, if_pos (rfl : (2:ℕ)=2), if_true] using hh
    · rw [if_neg h0]
      simpa only [if_neg h0, if_neg (by decide : (3:ℕ)≠2)] using hh
  · change y (B.ordinary j)=_
    exact (r5_mid_unit E2 E3 (r5Frames D) x _ _ (B.ordinary j) hm).symm
  · change y (B.successor (B.reserved j))=_
    exact (r5_mid_unit E2 E3 (r5Frames D) x _ _ (B.successor (B.reserved j)) hm).symm

theorem r5_nested_physical_eval (D : R5Frame) (E2 : R5E2) (E3 : R5E3) (x : Params→ℂ)
    (s : Fin 14) (j : Fin 26) :
    vecMul (r5PhysicalMid E2 E3 (r5Frames D) x (r5NestedSlots s) j)
      (literalHeadQuotient (s:=40) (b:=66) D (labels (midRaw x) (lab roster 5))) =
      ((r5NestedLiteral s (r5FixedS D s) D (r5FixedE E2 E3 s)).map (eval x)).col j := by
  have h := r5_bank_physical_eval D E2 E3 x s ((r5ActualBankEquiv s).symm j)
  rw [Equiv.apply_symm_apply] at h
  rw [←h]
  exact r5_nested_middle_projected s (r5FixedS D s) D (r5FixedE E2 E3 s) x j

#print axioms r5_bank_descriptor
#print axioms r5_nested_physical_eval
end
end RectangularH3.SmallWide.Split176
