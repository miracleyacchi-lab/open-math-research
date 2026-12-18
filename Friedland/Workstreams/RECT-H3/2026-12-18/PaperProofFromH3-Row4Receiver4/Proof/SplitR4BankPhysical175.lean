import SplitR4RankPack175
import SplitR4Physical175
import SplitR4Frames175
import SplitR3Frames174

namespace RectangularH3.SmallWide.Split175
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split159.Pilot RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split169
open RectangularH3.SmallWide.Split172
open RectangularH3.SmallWide.Split174 (common_Hc_eval)
noncomputable section

def R4Desc.middle : R4Desc → Option ℕ
  | .unit m _ => some m
  | .combo .. => none

def R4Desc.core : R4Desc → Option (ℕ × ℕ)
  | .unit .. => none
  | .combo i _ k _ => some (i,k)

def r4BankCore (s : Fin 12) : R4ActualBank s → Option (ℕ × ℕ) :=
  let X := r4EmbeddingData s
  Sum.elim
    (Sum.elim (fun _ => none)
      (fun i : Fin X.survivors.length => some (if X.base=39 then 1 else 2,X.survivors[i.val])))
    (fun _ => none)

set_option maxHeartbeats 3500000 in
theorem r4_bank_descriptor (s : Fin 12) : ∀ j : R4ActualBank s,
    let i := r4BankToReceipt s (r4ActualBankTransport s j)
    let r := r4PhysicalRow (r4NestedSlots s) i
    (r.middle,r.core,r.third) =
      (r4BankActualMiddle s j,r4BankCore s j,(r4NestedThird s i).val) := by
  fin_cases s <;> decide +kernel

theorem r4_bank_descriptor' (s : Fin 12) (j : R4ActualBank s) :
    let i := r4ActualBankEquiv s j
    let r := r4PhysicalRow (r4NestedSlots s) i
    (r.middle,r.core,r.third) =
      (r4BankActualMiddle s j,r4BankCore s j,(r4NestedThird s i).val) :=
  r4_bank_descriptor s j

theorem r4_nested_physical_third (s : Fin 12) (j : Fin 27) :
    r4PhysicalThird (r4NestedSlots s) j=r4NestedThird s j := by
  have h := r4_bank_descriptor' s ((r4ActualBankEquiv s).symm j)
  dsimp only at h
  rw [Equiv.apply_symm_apply] at h
  exact Fin.ext (congrArg (fun z : Option ℕ × Option (ℕ × ℕ) × ℕ => z.2.2) h)

private theorem r4_mid_unit (E1 : R4E1) (E2 : R4E2) (F : Frames) (x : Params→ℂ)
    (s : Fin 39) (j : Fin 27) (p : Fin 593)
    (hp : (r4PhysicalRow s j).middle=some p.val) :
    r4PhysicalMid E1 E2 F x s j=midRaw x p := by
  let go (r : R4Desc) (h : r.valid) (he : r.middle=some p.val) :
      r4PhysicalMidAt E1 E2 F x r h=midRaw x p := by
    cases r with
    | unit m e => exact congrArg (midRaw x) (Fin.ext (Option.some.inj he))
    | combo i t k e => contradiction
  exact go _ _ hp

private theorem r4_mid_core (E1 : R4E1) (E2 : R4E2) (F : Frames) (x : Params→ℂ)
    (s : Fin 39) (j : Fin 27) (i : ℕ) (k : Fin 13)
    (hc : (r4PhysicalRow s j).core=some (i,k.val)) :
    r4PhysicalMid E1 E2 F x s j=
      (if i=1 then r4Core1 E1 (midRaw x) (Hc F x 2) k
       else r4Core2 E2 (midRaw x) (Hc F x 3) k) := by
  let go (r : R4Desc) (h : r.valid) (hc' : r.core=some (i,k.val)) :
      r4PhysicalMidAt E1 E2 F x r h=
        (if i=1 then r4Core1 E1 (midRaw x) (Hc F x 2) k
         else r4Core2 E2 (midRaw x) (Hc F x 3) k) := by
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
private theorem r4_core_eval (D : R4Frame) (E1 : R4E1) (E2 : R4E2) (x : Params→ℂ)
    (s : Fin 12) (k : Fin 13) :
    let X := r4EmbeddingData s
    let B := r4FrozenLabels X (r4_embedding_ok s)
    let y := midRaw x
    vecMul (coreMask X.cutoff (donorFrame (r4FixedE E1 E2 s)
      (labels y B.donor*literalHeadQuotient (b:=66) (s:=X.s) (r4FixedS D s)
        (labels y B.successor)) k)) (labels y B.donor) =
      if X.base=39 then
        r4Core1 E1 y (Hc (r4Frames D) x 2) k
      else
        r4Core2 E2 y (Hc (r4Frames D) x 3) k := by
  rw [common_Hc_eval (r4Frames D) x 2, common_Hc_eval (r4Frames D) x 3]
  fin_cases s <;> rfl

set_option maxHeartbeats 1200000 in
theorem r4_bank_physical_eval (D : R4Frame) (E1 : R4E1) (E2 : R4E2) (x : Params→ℂ)
    (s : Fin 12) (j : R4ActualBank s) :
    r4BankRawEval s (r4FixedS D s) (r4FixedE E1 E2 s) x j =
      r4PhysicalMid E1 E2 (r4Frames D) x (r4NestedSlots s) (r4ActualBankEquiv s j) := by
  have hb := r4_bank_descriptor' s j
  dsimp only at hb
  have hm := congrArg (fun z : Option ℕ × Option (ℕ × ℕ) × ℕ => z.1) hb
  have hc := congrArg (fun z : Option ℕ × Option (ℕ × ℕ) × ℕ => z.2.1) hb
  dsimp only at hm hc
  let X := r4EmbeddingData s
  let h := r4_embedding_ok s
  let B := r4FrozenLabels X h
  let y := midRaw x
  change (fun k => eval x (nestedRow B (r4FixedS D s) (r4FixedE E1 E2 s)
    (r4UnitsEmb X h) (r4SurvivesEmb X h) X.cutoff j k)) = _
  have hread := eval_nestedRow B (r4FixedS D s) (r4FixedE E1 E2 s)
    (r4UnitsEmb X h) (r4SurvivesEmb X h) X.cutoff y j
  change (fun k => eval x (nestedRow B (r4FixedS D s) (r4FixedE E1 E2 s)
    (r4UnitsEmb X h) (r4SurvivesEmb X h) X.cutoff j k)) = _ at hread
  rw [hread]
  rcases j with (j|j)|(j|j)
  · change vecMul (Pi.single (r4UnitsEmb X h j) 1) (labels y B.donor)=_
    rw [Matrix.single_one_vecMul]
    change y (B.donor (r4UnitsEmb X h j))=_
    exact (r4_mid_unit E1 E2 (r4Frames D) x _ _ (B.donor (r4UnitsEmb X h j)) hm).symm
  · let k := r4SurvivesEmb X h j
    change vecMul (coreMask X.cutoff (donorFrame (r4FixedE E1 E2 s) _ k)) (labels y B.donor)=_
    rw [r4_core_eval D E1 E2 x s k]
    have hh := (r4_mid_core E1 E2 (r4Frames D) x _ _ (if X.base=39 then 1 else 2) k hc).symm
    change (if X.base=39 then r4Core1 E1 (midRaw x) (Hc (r4Frames D) x 2) k else
      r4Core2 E2 (midRaw x) (Hc (r4Frames D) x 3) k)=_
    by_cases h0 : X.base=39
    · rw [if_pos h0]
      simpa only [if_pos h0, if_pos (rfl : (1:ℕ)=1), if_true] using hh
    · rw [if_neg h0]
      simpa only [if_neg h0, if_neg (by decide : (2:ℕ)≠1)] using hh
  · change y (B.ordinary j)=_
    exact (r4_mid_unit E1 E2 (r4Frames D) x _ _ (B.ordinary j) hm).symm
  · change y (B.successor (B.reserved j))=_
    exact (r4_mid_unit E1 E2 (r4Frames D) x _ _ (B.successor (B.reserved j)) hm).symm

theorem r4_nested_physical_eval (D : R4Frame) (E1 : R4E1) (E2 : R4E2) (x : Params→ℂ)
    (s : Fin 12) (j : Fin 27) :
    vecMul (r4PhysicalMid E1 E2 (r4Frames D) x (r4NestedSlots s) j)
      (literalHeadQuotient (s:=39) (b:=66) D (labels (midRaw x) (lab roster 4))) =
      ((r4NestedLiteral s (r4FixedS D s) D (r4FixedE E1 E2 s)).map (eval x)).col j := by
  have h := r4_bank_physical_eval D E1 E2 x s ((r4ActualBankEquiv s).symm j)
  rw [Equiv.apply_symm_apply] at h
  rw [←h]
  exact r4_nested_middle_projected s (r4FixedS D s) D (r4FixedE E1 E2 s) x j

#print axioms r4_bank_descriptor
#print axioms r4_nested_physical_eval
end
end RectangularH3.SmallWide.Split175
