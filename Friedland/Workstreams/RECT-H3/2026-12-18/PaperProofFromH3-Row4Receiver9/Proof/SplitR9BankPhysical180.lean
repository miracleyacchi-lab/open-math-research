import SplitR9RankPack180
import SplitR9Physical180
import SplitR9Frames180
import SplitR3Frames174

namespace RectangularH3.SmallWide.Split180
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split159.Pilot RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split169
open RectangularH3.SmallWide.Split172
open RectangularH3.SmallWide.Split174 (common_Hc_eval)
noncomputable section

def R9Desc.middle : R9Desc → Option ℕ
  | .unit m _ => some m
  | .combo .. => none

def R9Desc.core : R9Desc → Option (ℕ × ℕ)
  | .unit .. => none
  | .combo i _ k _ => some (i,k)

def r9BankCore (s : Fin 13) : R9ActualBank s → Option (ℕ × ℕ) :=
  let X := r9EmbeddingData s
  Sum.elim
    (Sum.elim (fun _ => none)
      (fun i : Fin X.survivors.length => some (if X.base=237 then 6 else 7,X.survivors[i.val])))
    (fun _ => none)

set_option maxHeartbeats 3500000 in
theorem r9_bank_descriptor (s : Fin 13) : ∀ j : R9ActualBank s,
    let i := r9BankToReceipt s (r9ActualBankTransport s j)
    let r := r9PhysicalRow (r9NestedSlots s) i
    (r.middle,r.core,r.third) =
      (r9BankActualMiddle s j,r9BankCore s j,(r9NestedThird s i).val) := by
  fin_cases s <;> decide +kernel

theorem r9_bank_descriptor' (s : Fin 13) (j : R9ActualBank s) :
    let i := r9ActualBankEquiv s j
    let r := r9PhysicalRow (r9NestedSlots s) i
    (r.middle,r.core,r.third) =
      (r9BankActualMiddle s j,r9BankCore s j,(r9NestedThird s i).val) :=
  r9_bank_descriptor s j

theorem r9_nested_physical_third (s : Fin 13) (j : Fin 26) :
    r9PhysicalThird (r9NestedSlots s) j=r9NestedThird s j := by
  have h := r9_bank_descriptor' s ((r9ActualBankEquiv s).symm j)
  dsimp only at h
  rw [Equiv.apply_symm_apply] at h
  exact Fin.ext (congrArg (fun z : Option ℕ × Option (ℕ × ℕ) × ℕ => z.2.2) h)

private theorem r9_mid_unit (E6 : R9E6) (E7 : R9E7) (F : Frames) (x : Params→ℂ)
    (s : Fin 39) (j : Fin 26) (p : Fin 593)
    (hp : (r9PhysicalRow s j).middle=some p.val) :
    r9PhysicalMid E6 E7 F x s j=midRaw x p := by
  let go (r : R9Desc) (h : r.valid) (he : r.middle=some p.val) :
      r9PhysicalMidAt E6 E7 F x r h=midRaw x p := by
    cases r with
    | unit m e => exact congrArg (midRaw x) (Fin.ext (Option.some.inj he))
    | combo i t k e => contradiction
  exact go _ _ hp

private theorem r9_mid_core (E6 : R9E6) (E7 : R9E7) (F : Frames) (x : Params→ℂ)
    (s : Fin 39) (j : Fin 26) (i : ℕ) (k : Fin 13)
    (hc : (r9PhysicalRow s j).core=some (i,k.val)) :
    r9PhysicalMid E6 E7 F x s j=
      (if i=6 then r9Core6 E6 (midRaw x) (Hc F x 7) k
       else r9Core7 E7 (midRaw x) (Hc F x 8) k) := by
  let go (r : R9Desc) (h : r.valid) (hc' : r.core=some (i,k.val)) :
      r9PhysicalMidAt E6 E7 F x r h=
        (if i=6 then r9Core6 E6 (midRaw x) (Hc F x 7) k
         else r9Core7 E7 (midRaw x) (Hc F x 8) k) := by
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
private theorem r9_core_eval (D : R9Frame) (E6 : R9E6) (E7 : R9E7) (x : Params→ℂ)
    (s : Fin 13) (k : Fin 13) :
    let X := r9EmbeddingData s
    let B := r9FrozenLabels X (r9_embedding_ok s)
    let y := midRaw x
    vecMul (coreMask X.cutoff (donorFrame (r9FixedE E6 E7 s)
      (labels y B.donor*literalHeadQuotient (b:=66) (s:=X.s) (r9FixedS D s)
        (labels y B.successor)) k)) (labels y B.donor) =
      if X.base=237 then
        r9Core6 E6 y (Hc (r9Frames D) x 7) k
      else
        r9Core7 E7 y (Hc (r9Frames D) x 8) k := by
  rw [common_Hc_eval (r9Frames D) x 7, common_Hc_eval (r9Frames D) x 8]
  fin_cases s <;> rfl

set_option maxHeartbeats 1200000 in
theorem r9_bank_physical_eval (D : R9Frame) (E6 : R9E6) (E7 : R9E7) (x : Params→ℂ)
    (s : Fin 13) (j : R9ActualBank s) :
    r9BankRawEval s (r9FixedS D s) (r9FixedE E6 E7 s) x j =
      r9PhysicalMid E6 E7 (r9Frames D) x (r9NestedSlots s) (r9ActualBankEquiv s j) := by
  have hb := r9_bank_descriptor' s j
  dsimp only at hb
  have hm := congrArg (fun z : Option ℕ × Option (ℕ × ℕ) × ℕ => z.1) hb
  have hc := congrArg (fun z : Option ℕ × Option (ℕ × ℕ) × ℕ => z.2.1) hb
  dsimp only at hm hc
  let X := r9EmbeddingData s
  let h := r9_embedding_ok s
  let B := r9FrozenLabels X h
  let y := midRaw x
  change (fun k => eval x (nestedRow B (r9FixedS D s) (r9FixedE E6 E7 s)
    (r9UnitsEmb X h) (r9SurvivesEmb X h) X.cutoff j k)) = _
  have hread := eval_nestedRow B (r9FixedS D s) (r9FixedE E6 E7 s)
    (r9UnitsEmb X h) (r9SurvivesEmb X h) X.cutoff y j
  change (fun k => eval x (nestedRow B (r9FixedS D s) (r9FixedE E6 E7 s)
    (r9UnitsEmb X h) (r9SurvivesEmb X h) X.cutoff j k)) = _ at hread
  rw [hread]
  rcases j with (j|j)|(j|j)
  · change vecMul (Pi.single (r9UnitsEmb X h j) 1) (labels y B.donor)=_
    rw [Matrix.single_one_vecMul]
    change y (B.donor (r9UnitsEmb X h j))=_
    exact (r9_mid_unit E6 E7 (r9Frames D) x _ _ (B.donor (r9UnitsEmb X h j)) hm).symm
  · let k := r9SurvivesEmb X h j
    change vecMul (coreMask X.cutoff (donorFrame (r9FixedE E6 E7 s) _ k)) (labels y B.donor)=_
    rw [r9_core_eval D E6 E7 x s k]
    have hh := (r9_mid_core E6 E7 (r9Frames D) x _ _ (if X.base=237 then 6 else 7) k hc).symm
    change (if X.base=237 then r9Core6 E6 (midRaw x) (Hc (r9Frames D) x 7) k else
      r9Core7 E7 (midRaw x) (Hc (r9Frames D) x 8) k)=_
    by_cases h0 : X.base=237
    · rw [if_pos h0]
      simpa only [if_pos h0, if_pos (rfl : (6:ℕ)=6), if_true] using hh
    · rw [if_neg h0]
      simpa only [if_neg h0, if_neg (by decide : (7:ℕ)≠6)] using hh
  · change y (B.ordinary j)=_
    exact (r9_mid_unit E6 E7 (r9Frames D) x _ _ (B.ordinary j) hm).symm
  · change y (B.successor (B.reserved j))=_
    exact (r9_mid_unit E6 E7 (r9Frames D) x _ _ (B.successor (B.reserved j)) hm).symm

theorem r9_nested_physical_eval (D : R9Frame) (E6 : R9E6) (E7 : R9E7) (x : Params→ℂ)
    (s : Fin 13) (j : Fin 26) :
    vecMul (r9PhysicalMid E6 E7 (r9Frames D) x (r9NestedSlots s) j)
      (literalHeadQuotient (s:=40) (b:=66) D (labels (midRaw x) (lab roster 9))) =
      ((r9NestedLiteral s (r9FixedS D s) D (r9FixedE E6 E7 s)).map (eval x)).col j := by
  have h := r9_bank_physical_eval D E6 E7 x s ((r9ActualBankEquiv s).symm j)
  rw [Equiv.apply_symm_apply] at h
  rw [←h]
  exact r9_nested_middle_projected s (r9FixedS D s) D (r9FixedE E6 E7 s) x j

#print axioms r9_bank_descriptor
#print axioms r9_nested_physical_eval
end
end RectangularH3.SmallWide.Split180
