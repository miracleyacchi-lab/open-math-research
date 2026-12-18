import SplitR10RankPack181
import SplitR10Physical181
import SplitR10Frames181
import SplitR3Frames174

namespace RectangularH3.SmallWide.Split181
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split159.Pilot RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split169
open RectangularH3.SmallWide.Split172
open RectangularH3.SmallWide.Split174 (common_Hc_eval)
noncomputable section

def R10Desc.middle : R10Desc → Option ℕ
  | .unit m _ => some m
  | .combo .. => none

def R10Desc.core : R10Desc → Option (ℕ × ℕ)
  | .unit .. => none
  | .combo i _ k _ => some (i,k)

def r10BankCore (s : Fin 14) : R10ActualBank s → Option (ℕ × ℕ) :=
  let X := r10EmbeddingData s
  Sum.elim
    (Sum.elim (fun _ => none)
      (fun i : Fin X.survivors.length => some (if X.base=276 then 7 else 8,X.survivors[i.val])))
    (fun _ => none)

set_option maxHeartbeats 3500000 in
theorem r10_bank_descriptor (s : Fin 14) : ∀ j : R10ActualBank s,
    let i := r10BankToReceipt s (r10ActualBankTransport s j)
    let r := r10PhysicalRow (r10NestedSlots s) i
    (r.middle,r.core,r.third) =
      (r10BankActualMiddle s j,r10BankCore s j,(r10NestedThird s i).val) := by
  fin_cases s <;> decide +kernel

theorem r10_bank_descriptor' (s : Fin 14) (j : R10ActualBank s) :
    let i := r10ActualBankEquiv s j
    let r := r10PhysicalRow (r10NestedSlots s) i
    (r.middle,r.core,r.third) =
      (r10BankActualMiddle s j,r10BankCore s j,(r10NestedThird s i).val) :=
  r10_bank_descriptor s j

theorem r10_nested_physical_third (s : Fin 14) (j : Fin 27) :
    r10PhysicalThird (r10NestedSlots s) j=r10NestedThird s j := by
  have h := r10_bank_descriptor' s ((r10ActualBankEquiv s).symm j)
  dsimp only at h
  rw [Equiv.apply_symm_apply] at h
  exact Fin.ext (congrArg (fun z : Option ℕ × Option (ℕ × ℕ) × ℕ => z.2.2) h)

private theorem r10_mid_unit (E7 : R10E7) (E8 : R10E8) (F : Frames) (x : Params→ℂ)
    (s : Fin 39) (j : Fin 27) (p : Fin 593)
    (hp : (r10PhysicalRow s j).middle=some p.val) :
    r10PhysicalMid E7 E8 F x s j=midRaw x p := by
  let go (r : R10Desc) (h : r.valid) (he : r.middle=some p.val) :
      r10PhysicalMidAt E7 E8 F x r h=midRaw x p := by
    cases r with
    | unit m e => exact congrArg (midRaw x) (Fin.ext (Option.some.inj he))
    | combo i t k e => contradiction
  exact go _ _ hp

private theorem r10_mid_core (E7 : R10E7) (E8 : R10E8) (F : Frames) (x : Params→ℂ)
    (s : Fin 39) (j : Fin 27) (i : ℕ) (k : Fin 13)
    (hc : (r10PhysicalRow s j).core=some (i,k.val)) :
    r10PhysicalMid E7 E8 F x s j=
      (if i=7 then r10Core7 E7 (midRaw x) (Hc F x 8) k
       else r10Core8 E8 (midRaw x) (Hc F x 9) k) := by
  let go (r : R10Desc) (h : r.valid) (hc' : r.core=some (i,k.val)) :
      r10PhysicalMidAt E7 E8 F x r h=
        (if i=7 then r10Core7 E7 (midRaw x) (Hc F x 8) k
         else r10Core8 E8 (midRaw x) (Hc F x 9) k) := by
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
private theorem r10_core_eval (D : R10Frame) (E7 : R10E7) (E8 : R10E8) (x : Params→ℂ)
    (s : Fin 14) (k : Fin 13) :
    let X := r10EmbeddingData s
    let B := r10FrozenLabels X (r10_embedding_ok s)
    let y := midRaw x
    vecMul (coreMask X.cutoff (donorFrame (r10FixedE E7 E8 s)
      (labels y B.donor*literalHeadQuotient (b:=66) (s:=X.s) (r10FixedS D s)
        (labels y B.successor)) k)) (labels y B.donor) =
      if X.base=276 then
        r10Core7 E7 y (Hc (r10Frames D) x 8) k
      else
        r10Core8 E8 y (Hc (r10Frames D) x 9) k := by
  rw [common_Hc_eval (r10Frames D) x 8, common_Hc_eval (r10Frames D) x 9]
  fin_cases s <;> rfl

set_option maxHeartbeats 1200000 in
theorem r10_bank_physical_eval (D : R10Frame) (E7 : R10E7) (E8 : R10E8) (x : Params→ℂ)
    (s : Fin 14) (j : R10ActualBank s) :
    r10BankRawEval s (r10FixedS D s) (r10FixedE E7 E8 s) x j =
      r10PhysicalMid E7 E8 (r10Frames D) x (r10NestedSlots s) (r10ActualBankEquiv s j) := by
  have hb := r10_bank_descriptor' s j
  dsimp only at hb
  have hm := congrArg (fun z : Option ℕ × Option (ℕ × ℕ) × ℕ => z.1) hb
  have hc := congrArg (fun z : Option ℕ × Option (ℕ × ℕ) × ℕ => z.2.1) hb
  dsimp only at hm hc
  let X := r10EmbeddingData s
  let h := r10_embedding_ok s
  let B := r10FrozenLabels X h
  let y := midRaw x
  change (fun k => eval x (nestedRow B (r10FixedS D s) (r10FixedE E7 E8 s)
    (r10UnitsEmb X h) (r10SurvivesEmb X h) X.cutoff j k)) = _
  have hread := eval_nestedRow B (r10FixedS D s) (r10FixedE E7 E8 s)
    (r10UnitsEmb X h) (r10SurvivesEmb X h) X.cutoff y j
  change (fun k => eval x (nestedRow B (r10FixedS D s) (r10FixedE E7 E8 s)
    (r10UnitsEmb X h) (r10SurvivesEmb X h) X.cutoff j k)) = _ at hread
  rw [hread]
  rcases j with (j|j)|(j|j)
  · change vecMul (Pi.single (r10UnitsEmb X h j) 1) (labels y B.donor)=_
    rw [Matrix.single_one_vecMul]
    change y (B.donor (r10UnitsEmb X h j))=_
    exact (r10_mid_unit E7 E8 (r10Frames D) x _ _ (B.donor (r10UnitsEmb X h j)) hm).symm
  · let k := r10SurvivesEmb X h j
    change vecMul (coreMask X.cutoff (donorFrame (r10FixedE E7 E8 s) _ k)) (labels y B.donor)=_
    rw [r10_core_eval D E7 E8 x s k]
    have hh := (r10_mid_core E7 E8 (r10Frames D) x _ _ (if X.base=276 then 7 else 8) k hc).symm
    change (if X.base=276 then r10Core7 E7 (midRaw x) (Hc (r10Frames D) x 8) k else
      r10Core8 E8 (midRaw x) (Hc (r10Frames D) x 9) k)=_
    by_cases h0 : X.base=276
    · rw [if_pos h0]
      simpa only [if_pos h0, if_pos (rfl : (7:ℕ)=7), if_true] using hh
    · rw [if_neg h0]
      simpa only [if_neg h0, if_neg (by decide : (8:ℕ)≠7)] using hh
  · change y (B.ordinary j)=_
    exact (r10_mid_unit E7 E8 (r10Frames D) x _ _ (B.ordinary j) hm).symm
  · change y (B.successor (B.reserved j))=_
    exact (r10_mid_unit E7 E8 (r10Frames D) x _ _ (B.successor (B.reserved j)) hm).symm

theorem r10_nested_physical_eval (D : R10Frame) (E7 : R10E7) (E8 : R10E8) (x : Params→ℂ)
    (s : Fin 14) (j : Fin 27) :
    vecMul (r10PhysicalMid E7 E8 (r10Frames D) x (r10NestedSlots s) j)
      (literalHeadQuotient (s:=39) (b:=66) D (labels (midRaw x) (lab roster 10))) =
      ((r10NestedLiteral s (r10FixedS D s) D (r10FixedE E7 E8 s)).map (eval x)).col j := by
  have h := r10_bank_physical_eval D E7 E8 x s ((r10ActualBankEquiv s).symm j)
  rw [Equiv.apply_symm_apply] at h
  rw [←h]
  exact r10_nested_middle_projected s (r10FixedS D s) D (r10FixedE E7 E8 s) x j

#print axioms r10_bank_descriptor
#print axioms r10_nested_physical_eval
end
end RectangularH3.SmallWide.Split181
