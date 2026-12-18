import SplitR8RankPack179
import SplitR8Physical179
import SplitR8Frames179
import SplitR3Frames174

namespace RectangularH3.SmallWide.Split179
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split159.Pilot RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split169
open RectangularH3.SmallWide.Split172
open RectangularH3.SmallWide.Split174 (common_Hc_eval)
noncomputable section

def R8Desc.middle : R8Desc → Option ℕ
  | .unit m _ => some m
  | .combo .. => none

def R8Desc.core : R8Desc → Option (ℕ × ℕ)
  | .unit .. => none
  | .combo i _ k _ => some (i,k)

def r8BankCore (s : Fin 13) : R8ActualBank s → Option (ℕ × ℕ) :=
  let X := r8EmbeddingData s
  Sum.elim
    (Sum.elim (fun _ => none)
      (fun i : Fin X.survivors.length => some (if X.base=197 then 5 else 6,X.survivors[i.val])))
    (fun _ => none)

set_option maxHeartbeats 3500000 in
theorem r8_bank_descriptor (s : Fin 13) : ∀ j : R8ActualBank s,
    let i := r8BankToReceipt s (r8ActualBankTransport s j)
    let r := r8PhysicalRow (r8NestedSlots s) i
    (r.middle,r.core,r.third) =
      (r8BankActualMiddle s j,r8BankCore s j,(r8NestedThird s i).val) := by
  fin_cases s <;> decide +kernel

theorem r8_bank_descriptor' (s : Fin 13) (j : R8ActualBank s) :
    let i := r8ActualBankEquiv s j
    let r := r8PhysicalRow (r8NestedSlots s) i
    (r.middle,r.core,r.third) =
      (r8BankActualMiddle s j,r8BankCore s j,(r8NestedThird s i).val) :=
  r8_bank_descriptor s j

theorem r8_nested_physical_third (s : Fin 13) (j : Fin 27) :
    r8PhysicalThird (r8NestedSlots s) j=r8NestedThird s j := by
  have h := r8_bank_descriptor' s ((r8ActualBankEquiv s).symm j)
  dsimp only at h
  rw [Equiv.apply_symm_apply] at h
  exact Fin.ext (congrArg (fun z : Option ℕ × Option (ℕ × ℕ) × ℕ => z.2.2) h)

private theorem r8_mid_unit (E5 : R8E5) (E6 : R8E6) (F : Frames) (x : Params→ℂ)
    (s : Fin 39) (j : Fin 27) (p : Fin 593)
    (hp : (r8PhysicalRow s j).middle=some p.val) :
    r8PhysicalMid E5 E6 F x s j=midRaw x p := by
  let go (r : R8Desc) (h : r.valid) (he : r.middle=some p.val) :
      r8PhysicalMidAt E5 E6 F x r h=midRaw x p := by
    cases r with
    | unit m e => exact congrArg (midRaw x) (Fin.ext (Option.some.inj he))
    | combo i t k e => contradiction
  exact go _ _ hp

private theorem r8_mid_core (E5 : R8E5) (E6 : R8E6) (F : Frames) (x : Params→ℂ)
    (s : Fin 39) (j : Fin 27) (i : ℕ) (k : Fin 13)
    (hc : (r8PhysicalRow s j).core=some (i,k.val)) :
    r8PhysicalMid E5 E6 F x s j=
      (if i=5 then r8Core5 E5 (midRaw x) (Hc F x 6) k
       else r8Core6 E6 (midRaw x) (Hc F x 7) k) := by
  let go (r : R8Desc) (h : r.valid) (hc' : r.core=some (i,k.val)) :
      r8PhysicalMidAt E5 E6 F x r h=
        (if i=5 then r8Core5 E5 (midRaw x) (Hc F x 6) k
         else r8Core6 E6 (midRaw x) (Hc F x 7) k) := by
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
private theorem r8_core_eval (D : R8Frame) (E5 : R8E5) (E6 : R8E6) (x : Params→ℂ)
    (s : Fin 13) (k : Fin 13) :
    let X := r8EmbeddingData s
    let B := r8FrozenLabels X (r8_embedding_ok s)
    let y := midRaw x
    vecMul (coreMask X.cutoff (donorFrame (r8FixedE E5 E6 s)
      (labels y B.donor*literalHeadQuotient (b:=66) (s:=X.s) (r8FixedS D s)
        (labels y B.successor)) k)) (labels y B.donor) =
      if X.base=197 then
        r8Core5 E5 y (Hc (r8Frames D) x 6) k
      else
        r8Core6 E6 y (Hc (r8Frames D) x 7) k := by
  rw [common_Hc_eval (r8Frames D) x 6, common_Hc_eval (r8Frames D) x 7]
  fin_cases s <;> rfl

set_option maxHeartbeats 1200000 in
theorem r8_bank_physical_eval (D : R8Frame) (E5 : R8E5) (E6 : R8E6) (x : Params→ℂ)
    (s : Fin 13) (j : R8ActualBank s) :
    r8BankRawEval s (r8FixedS D s) (r8FixedE E5 E6 s) x j =
      r8PhysicalMid E5 E6 (r8Frames D) x (r8NestedSlots s) (r8ActualBankEquiv s j) := by
  have hb := r8_bank_descriptor' s j
  dsimp only at hb
  have hm := congrArg (fun z : Option ℕ × Option (ℕ × ℕ) × ℕ => z.1) hb
  have hc := congrArg (fun z : Option ℕ × Option (ℕ × ℕ) × ℕ => z.2.1) hb
  dsimp only at hm hc
  let X := r8EmbeddingData s
  let h := r8_embedding_ok s
  let B := r8FrozenLabels X h
  let y := midRaw x
  change (fun k => eval x (nestedRow B (r8FixedS D s) (r8FixedE E5 E6 s)
    (r8UnitsEmb X h) (r8SurvivesEmb X h) X.cutoff j k)) = _
  have hread := eval_nestedRow B (r8FixedS D s) (r8FixedE E5 E6 s)
    (r8UnitsEmb X h) (r8SurvivesEmb X h) X.cutoff y j
  change (fun k => eval x (nestedRow B (r8FixedS D s) (r8FixedE E5 E6 s)
    (r8UnitsEmb X h) (r8SurvivesEmb X h) X.cutoff j k)) = _ at hread
  rw [hread]
  rcases j with (j|j)|(j|j)
  · change vecMul (Pi.single (r8UnitsEmb X h j) 1) (labels y B.donor)=_
    rw [Matrix.single_one_vecMul]
    change y (B.donor (r8UnitsEmb X h j))=_
    exact (r8_mid_unit E5 E6 (r8Frames D) x _ _ (B.donor (r8UnitsEmb X h j)) hm).symm
  · let k := r8SurvivesEmb X h j
    change vecMul (coreMask X.cutoff (donorFrame (r8FixedE E5 E6 s) _ k)) (labels y B.donor)=_
    rw [r8_core_eval D E5 E6 x s k]
    have hh := (r8_mid_core E5 E6 (r8Frames D) x _ _ (if X.base=197 then 5 else 6) k hc).symm
    change (if X.base=197 then r8Core5 E5 (midRaw x) (Hc (r8Frames D) x 6) k else
      r8Core6 E6 (midRaw x) (Hc (r8Frames D) x 7) k)=_
    by_cases h0 : X.base=197
    · rw [if_pos h0]
      simpa only [if_pos h0, if_pos (rfl : (5:ℕ)=5), if_true] using hh
    · rw [if_neg h0]
      simpa only [if_neg h0, if_neg (by decide : (6:ℕ)≠5)] using hh
  · change y (B.ordinary j)=_
    exact (r8_mid_unit E5 E6 (r8Frames D) x _ _ (B.ordinary j) hm).symm
  · change y (B.successor (B.reserved j))=_
    exact (r8_mid_unit E5 E6 (r8Frames D) x _ _ (B.successor (B.reserved j)) hm).symm

theorem r8_nested_physical_eval (D : R8Frame) (E5 : R8E5) (E6 : R8E6) (x : Params→ℂ)
    (s : Fin 13) (j : Fin 27) :
    vecMul (r8PhysicalMid E5 E6 (r8Frames D) x (r8NestedSlots s) j)
      (literalHeadQuotient (s:=39) (b:=66) D (labels (midRaw x) (lab roster 8))) =
      ((r8NestedLiteral s (r8FixedS D s) D (r8FixedE E5 E6 s)).map (eval x)).col j := by
  have h := r8_bank_physical_eval D E5 E6 x s ((r8ActualBankEquiv s).symm j)
  rw [Equiv.apply_symm_apply] at h
  rw [←h]
  exact r8_nested_middle_projected s (r8FixedS D s) D (r8FixedE E5 E6 s) x j

#print axioms r8_bank_descriptor
#print axioms r8_nested_physical_eval
end
end RectangularH3.SmallWide.Split179
