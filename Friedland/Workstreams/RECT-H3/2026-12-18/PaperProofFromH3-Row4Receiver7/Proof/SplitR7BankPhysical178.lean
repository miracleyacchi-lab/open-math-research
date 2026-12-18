import SplitR7RankPack178
import SplitR7Physical178
import SplitR7Frames178
import SplitR3Frames174

namespace RectangularH3.SmallWide.Split178
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split159.Pilot RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split169
open RectangularH3.SmallWide.Split172
open RectangularH3.SmallWide.Split174 (common_Hc_eval)
noncomputable section

def R7Desc.middle : R7Desc → Option ℕ
  | .unit m _ => some m
  | .combo .. => none

def R7Desc.core : R7Desc → Option (ℕ × ℕ)
  | .unit .. => none
  | .combo i _ k _ => some (i,k)

def r7BankCore (s : Fin 14) : R7ActualBank s → Option (ℕ × ℕ) :=
  let X := r7EmbeddingData s
  Sum.elim
    (Sum.elim (fun _ => none)
      (fun i : Fin X.survivors.length => some (if X.base=158 then 4 else 5,X.survivors[i.val])))
    (fun _ => none)

set_option maxHeartbeats 3500000 in
theorem r7_bank_descriptor (s : Fin 14) : ∀ j : R7ActualBank s,
    let i := r7BankToReceipt s (r7ActualBankTransport s j)
    let r := r7PhysicalRow (r7NestedSlots s) i
    (r.middle,r.core,r.third) =
      (r7BankActualMiddle s j,r7BankCore s j,(r7NestedThird s i).val) := by
  fin_cases s <;> decide +kernel

theorem r7_bank_descriptor' (s : Fin 14) (j : R7ActualBank s) :
    let i := r7ActualBankEquiv s j
    let r := r7PhysicalRow (r7NestedSlots s) i
    (r.middle,r.core,r.third) =
      (r7BankActualMiddle s j,r7BankCore s j,(r7NestedThird s i).val) :=
  r7_bank_descriptor s j

theorem r7_nested_physical_third (s : Fin 14) (j : Fin 26) :
    r7PhysicalThird (r7NestedSlots s) j=r7NestedThird s j := by
  have h := r7_bank_descriptor' s ((r7ActualBankEquiv s).symm j)
  dsimp only at h
  rw [Equiv.apply_symm_apply] at h
  exact Fin.ext (congrArg (fun z : Option ℕ × Option (ℕ × ℕ) × ℕ => z.2.2) h)

private theorem r7_mid_unit (E4 : R7E4) (E5 : R7E5) (F : Frames) (x : Params→ℂ)
    (s : Fin 39) (j : Fin 26) (p : Fin 593)
    (hp : (r7PhysicalRow s j).middle=some p.val) :
    r7PhysicalMid E4 E5 F x s j=midRaw x p := by
  let go (r : R7Desc) (h : r.valid) (he : r.middle=some p.val) :
      r7PhysicalMidAt E4 E5 F x r h=midRaw x p := by
    cases r with
    | unit m e => exact congrArg (midRaw x) (Fin.ext (Option.some.inj he))
    | combo i t k e => contradiction
  exact go _ _ hp

private theorem r7_mid_core (E4 : R7E4) (E5 : R7E5) (F : Frames) (x : Params→ℂ)
    (s : Fin 39) (j : Fin 26) (i : ℕ) (k : Fin 13)
    (hc : (r7PhysicalRow s j).core=some (i,k.val)) :
    r7PhysicalMid E4 E5 F x s j=
      (if i=4 then r7Core4 E4 (midRaw x) (Hc F x 5) k
       else r7Core5 E5 (midRaw x) (Hc F x 6) k) := by
  let go (r : R7Desc) (h : r.valid) (hc' : r.core=some (i,k.val)) :
      r7PhysicalMidAt E4 E5 F x r h=
        (if i=4 then r7Core4 E4 (midRaw x) (Hc F x 5) k
         else r7Core5 E5 (midRaw x) (Hc F x 6) k) := by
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
private theorem r7_core_eval (D : R7Frame) (E4 : R7E4) (E5 : R7E5) (x : Params→ℂ)
    (s : Fin 14) (k : Fin 13) :
    let X := r7EmbeddingData s
    let B := r7FrozenLabels X (r7_embedding_ok s)
    let y := midRaw x
    vecMul (coreMask X.cutoff (donorFrame (r7FixedE E4 E5 s)
      (labels y B.donor*literalHeadQuotient (b:=66) (s:=X.s) (r7FixedS D s)
        (labels y B.successor)) k)) (labels y B.donor) =
      if X.base=158 then
        r7Core4 E4 y (Hc (r7Frames D) x 5) k
      else
        r7Core5 E5 y (Hc (r7Frames D) x 6) k := by
  rw [common_Hc_eval (r7Frames D) x 5, common_Hc_eval (r7Frames D) x 6]
  fin_cases s <;> rfl

set_option maxHeartbeats 1200000 in
theorem r7_bank_physical_eval (D : R7Frame) (E4 : R7E4) (E5 : R7E5) (x : Params→ℂ)
    (s : Fin 14) (j : R7ActualBank s) :
    r7BankRawEval s (r7FixedS D s) (r7FixedE E4 E5 s) x j =
      r7PhysicalMid E4 E5 (r7Frames D) x (r7NestedSlots s) (r7ActualBankEquiv s j) := by
  have hb := r7_bank_descriptor' s j
  dsimp only at hb
  have hm := congrArg (fun z : Option ℕ × Option (ℕ × ℕ) × ℕ => z.1) hb
  have hc := congrArg (fun z : Option ℕ × Option (ℕ × ℕ) × ℕ => z.2.1) hb
  dsimp only at hm hc
  let X := r7EmbeddingData s
  let h := r7_embedding_ok s
  let B := r7FrozenLabels X h
  let y := midRaw x
  change (fun k => eval x (nestedRow B (r7FixedS D s) (r7FixedE E4 E5 s)
    (r7UnitsEmb X h) (r7SurvivesEmb X h) X.cutoff j k)) = _
  have hread := eval_nestedRow B (r7FixedS D s) (r7FixedE E4 E5 s)
    (r7UnitsEmb X h) (r7SurvivesEmb X h) X.cutoff y j
  change (fun k => eval x (nestedRow B (r7FixedS D s) (r7FixedE E4 E5 s)
    (r7UnitsEmb X h) (r7SurvivesEmb X h) X.cutoff j k)) = _ at hread
  rw [hread]
  rcases j with (j|j)|(j|j)
  · change vecMul (Pi.single (r7UnitsEmb X h j) 1) (labels y B.donor)=_
    rw [Matrix.single_one_vecMul]
    change y (B.donor (r7UnitsEmb X h j))=_
    exact (r7_mid_unit E4 E5 (r7Frames D) x _ _ (B.donor (r7UnitsEmb X h j)) hm).symm
  · let k := r7SurvivesEmb X h j
    change vecMul (coreMask X.cutoff (donorFrame (r7FixedE E4 E5 s) _ k)) (labels y B.donor)=_
    rw [r7_core_eval D E4 E5 x s k]
    have hh := (r7_mid_core E4 E5 (r7Frames D) x _ _ (if X.base=158 then 4 else 5) k hc).symm
    change (if X.base=158 then r7Core4 E4 (midRaw x) (Hc (r7Frames D) x 5) k else
      r7Core5 E5 (midRaw x) (Hc (r7Frames D) x 6) k)=_
    by_cases h0 : X.base=158
    · rw [if_pos h0]
      simpa only [if_pos h0, if_pos (rfl : (4:ℕ)=4), if_true] using hh
    · rw [if_neg h0]
      simpa only [if_neg h0, if_neg (by decide : (5:ℕ)≠4)] using hh
  · change y (B.ordinary j)=_
    exact (r7_mid_unit E4 E5 (r7Frames D) x _ _ (B.ordinary j) hm).symm
  · change y (B.successor (B.reserved j))=_
    exact (r7_mid_unit E4 E5 (r7Frames D) x _ _ (B.successor (B.reserved j)) hm).symm

theorem r7_nested_physical_eval (D : R7Frame) (E4 : R7E4) (E5 : R7E5) (x : Params→ℂ)
    (s : Fin 14) (j : Fin 26) :
    vecMul (r7PhysicalMid E4 E5 (r7Frames D) x (r7NestedSlots s) j)
      (literalHeadQuotient (s:=40) (b:=66) D (labels (midRaw x) (lab roster 7))) =
      ((r7NestedLiteral s (r7FixedS D s) D (r7FixedE E4 E5 s)).map (eval x)).col j := by
  have h := r7_bank_physical_eval D E4 E5 x s ((r7ActualBankEquiv s).symm j)
  rw [Equiv.apply_symm_apply] at h
  rw [←h]
  exact r7_nested_middle_projected s (r7FixedS D s) D (r7FixedE E4 E5 s) x j

#print axioms r7_bank_descriptor
#print axioms r7_nested_physical_eval
end
end RectangularH3.SmallWide.Split178
