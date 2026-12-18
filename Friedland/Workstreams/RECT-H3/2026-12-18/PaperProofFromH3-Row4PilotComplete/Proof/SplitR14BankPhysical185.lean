import SplitR14RankPack185
import SplitR14Physical185
import SplitR14Frames185
import SplitR3Frames174

namespace RectangularH3.SmallWide.Split185
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split159.Pilot RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split169
open RectangularH3.SmallWide.Split172
open RectangularH3.SmallWide.Split174 (common_Hc_eval)
noncomputable section

def R14Desc.middle : R14Desc → Option ℕ
  | .unit m _ => some m
  | .combo .. => none

def R14Desc.core : R14Desc → Option (ℕ × ℕ)
  | .unit .. => none
  | .combo i _ k _ => some (i,k)

def r14BankCore (s : Fin 10) : R14ActualBank s → Option (ℕ × ℕ) :=
  let X := r14EmbeddingData s
  Sum.elim
    (Sum.elim (fun _ => none)
      (fun i : Fin X.survivors.length => some (if X.base=434 then 11 else 12,X.survivors[i.val])))
    (fun _ => none)

set_option maxHeartbeats 3500000 in
theorem r14_bank_descriptor (s : Fin 10) : ∀ j : R14ActualBank s,
    let i := r14BankToReceipt s (r14ActualBankTransport s j)
    let r := r14PhysicalRow (r14NestedSlots s) i
    (r.middle,r.core,r.third) =
      (r14BankActualMiddle s j,r14BankCore s j,(r14NestedThird s i).val) := by
  fin_cases s <;> decide +kernel

theorem r14_bank_descriptor' (s : Fin 10) (j : R14ActualBank s) :
    let i := r14ActualBankEquiv s j
    let r := r14PhysicalRow (r14NestedSlots s) i
    (r.middle,r.core,r.third) =
      (r14BankActualMiddle s j,r14BankCore s j,(r14NestedThird s i).val) :=
  r14_bank_descriptor s j

theorem r14_nested_physical_third (s : Fin 10) (j : Fin 26) :
    r14PhysicalThird (r14NestedSlots s) j=r14NestedThird s j := by
  have h := r14_bank_descriptor' s ((r14ActualBankEquiv s).symm j)
  dsimp only at h
  rw [Equiv.apply_symm_apply] at h
  exact Fin.ext (congrArg (fun z : Option ℕ × Option (ℕ × ℕ) × ℕ => z.2.2) h)

private theorem r14_mid_unit (E11 : R14E11) (E12 : R14E12) (F : Frames) (x : Params→ℂ)
    (s : Fin 38) (j : Fin 26) (p : Fin 593)
    (hp : (r14PhysicalRow s j).middle=some p.val) :
    r14PhysicalMid E11 E12 F x s j=midRaw x p := by
  let go (r : R14Desc) (h : r.valid) (he : r.middle=some p.val) :
      r14PhysicalMidAt E11 E12 F x r h=midRaw x p := by
    cases r with
    | unit m e => exact congrArg (midRaw x) (Fin.ext (Option.some.inj he))
    | combo i t k e => contradiction
  exact go _ _ hp

private theorem r14_mid_core (E11 : R14E11) (E12 : R14E12) (F : Frames) (x : Params→ℂ)
    (s : Fin 38) (j : Fin 26) (i : ℕ) (k : Fin 13)
    (hc : (r14PhysicalRow s j).core=some (i,k.val)) :
    r14PhysicalMid E11 E12 F x s j=
      (if i=11 then r14Core11 E11 (midRaw x) (Hc F x 12) k
       else r14Core12 E12 (midRaw x) (Hc F x 13) k) := by
  let go (r : R14Desc) (h : r.valid) (hc' : r.core=some (i,k.val)) :
      r14PhysicalMidAt E11 E12 F x r h=
        (if i=11 then r14Core11 E11 (midRaw x) (Hc F x 12) k
         else r14Core12 E12 (midRaw x) (Hc F x 13) k) := by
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
private theorem r14_core_eval (D : R14Frame) (E11 : R14E11) (E12 : R14E12) (x : Params→ℂ)
    (s : Fin 10) (k : Fin 13) :
    let X := r14EmbeddingData s
    let B := r14FrozenLabels X (r14_embedding_ok s)
    let y := midRaw x
    vecMul (coreMask X.cutoff (donorFrame (r14FixedE E11 E12 s)
      (labels y B.donor*literalHeadQuotient (b:=66) (s:=X.s) (r14FixedS D s)
        (labels y B.successor)) k)) (labels y B.donor) =
      if X.base=434 then
        r14Core11 E11 y (Hc (r14Frames D) x 12) k
      else
        r14Core12 E12 y (Hc (r14Frames D) x 13) k := by
  rw [common_Hc_eval (r14Frames D) x 12, common_Hc_eval (r14Frames D) x 13]
  fin_cases s <;> rfl

set_option maxHeartbeats 1200000 in
theorem r14_bank_physical_eval (D : R14Frame) (E11 : R14E11) (E12 : R14E12) (x : Params→ℂ)
    (s : Fin 10) (j : R14ActualBank s) :
    r14BankRawEval s (r14FixedS D s) (r14FixedE E11 E12 s) x j =
      r14PhysicalMid E11 E12 (r14Frames D) x (r14NestedSlots s) (r14ActualBankEquiv s j) := by
  have hb := r14_bank_descriptor' s j
  dsimp only at hb
  have hm := congrArg (fun z : Option ℕ × Option (ℕ × ℕ) × ℕ => z.1) hb
  have hc := congrArg (fun z : Option ℕ × Option (ℕ × ℕ) × ℕ => z.2.1) hb
  dsimp only at hm hc
  let X := r14EmbeddingData s
  let h := r14_embedding_ok s
  let B := r14FrozenLabels X h
  let y := midRaw x
  change (fun k => eval x (nestedRow B (r14FixedS D s) (r14FixedE E11 E12 s)
    (r14UnitsEmb X h) (r14SurvivesEmb X h) X.cutoff j k)) = _
  have hread := eval_nestedRow B (r14FixedS D s) (r14FixedE E11 E12 s)
    (r14UnitsEmb X h) (r14SurvivesEmb X h) X.cutoff y j
  change (fun k => eval x (nestedRow B (r14FixedS D s) (r14FixedE E11 E12 s)
    (r14UnitsEmb X h) (r14SurvivesEmb X h) X.cutoff j k)) = _ at hread
  rw [hread]
  rcases j with (j|j)|(j|j)
  · change vecMul (Pi.single (r14UnitsEmb X h j) 1) (labels y B.donor)=_
    rw [Matrix.single_one_vecMul]
    change y (B.donor (r14UnitsEmb X h j))=_
    exact (r14_mid_unit E11 E12 (r14Frames D) x _ _ (B.donor (r14UnitsEmb X h j)) hm).symm
  · let k := r14SurvivesEmb X h j
    change vecMul (coreMask X.cutoff (donorFrame (r14FixedE E11 E12 s) _ k)) (labels y B.donor)=_
    rw [r14_core_eval D E11 E12 x s k]
    have hh := (r14_mid_core E11 E12 (r14Frames D) x _ _ (if X.base=434 then 11 else 12) k hc).symm
    change (if X.base=434 then r14Core11 E11 (midRaw x) (Hc (r14Frames D) x 12) k else
      r14Core12 E12 (midRaw x) (Hc (r14Frames D) x 13) k)=_
    by_cases h0 : X.base=434
    · rw [if_pos h0]
      simpa only [if_pos h0, if_pos (rfl : (11:ℕ)=11), if_true] using hh
    · rw [if_neg h0]
      simpa only [if_neg h0, if_neg (by decide : (12:ℕ)≠11)] using hh
  · change y (B.ordinary j)=_
    exact (r14_mid_unit E11 E12 (r14Frames D) x _ _ (B.ordinary j) hm).symm
  · change y (B.successor (B.reserved j))=_
    exact (r14_mid_unit E11 E12 (r14Frames D) x _ _ (B.successor (B.reserved j)) hm).symm

theorem r14_nested_physical_eval (D : R14Frame) (E11 : R14E11) (E12 : R14E12) (x : Params→ℂ)
    (s : Fin 10) (j : Fin 26) :
    vecMul (r14PhysicalMid E11 E12 (r14Frames D) x (r14NestedSlots s) j)
      (literalHeadQuotient (s:=40) (b:=66) D (labels (midRaw x) (lab roster 14))) =
      ((r14NestedLiteral s (r14FixedS D s) D (r14FixedE E11 E12 s)).map (eval x)).col j := by
  have h := r14_bank_physical_eval D E11 E12 x s ((r14ActualBankEquiv s).symm j)
  rw [Equiv.apply_symm_apply] at h
  rw [←h]
  exact r14_nested_middle_projected s (r14FixedS D s) D (r14FixedE E11 E12 s) x j

#print axioms r14_bank_descriptor
#print axioms r14_nested_physical_eval
end
end RectangularH3.SmallWide.Split185
