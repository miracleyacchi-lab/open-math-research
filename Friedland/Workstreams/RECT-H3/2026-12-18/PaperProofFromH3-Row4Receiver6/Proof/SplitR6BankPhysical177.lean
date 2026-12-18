import SplitR6RankPack177
import SplitR6Physical177
import SplitR6Frames177
import SplitR3Frames174

namespace RectangularH3.SmallWide.Split177
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split159.Pilot RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split169
open RectangularH3.SmallWide.Split172
open RectangularH3.SmallWide.Split174 (common_Hc_eval)
noncomputable section

def R6Desc.middle : R6Desc → Option ℕ
  | .unit m _ => some m
  | .combo .. => none

def R6Desc.core : R6Desc → Option (ℕ × ℕ)
  | .unit .. => none
  | .combo i _ k _ => some (i,k)

def r6BankCore (s : Fin 11) : R6ActualBank s → Option (ℕ × ℕ) :=
  let X := r6EmbeddingData s
  Sum.elim
    (Sum.elim (fun _ => none)
      (fun i : Fin X.survivors.length => some (if X.base=118 then 3 else 4,X.survivors[i.val])))
    (fun _ => none)

set_option maxHeartbeats 3500000 in
theorem r6_bank_descriptor (s : Fin 11) : ∀ j : R6ActualBank s,
    let i := r6BankToReceipt s (r6ActualBankTransport s j)
    let r := r6PhysicalRow (r6NestedSlots s) i
    (r.middle,r.core,r.third) =
      (r6BankActualMiddle s j,r6BankCore s j,(r6NestedThird s i).val) := by
  fin_cases s <;> decide +kernel

theorem r6_bank_descriptor' (s : Fin 11) (j : R6ActualBank s) :
    let i := r6ActualBankEquiv s j
    let r := r6PhysicalRow (r6NestedSlots s) i
    (r.middle,r.core,r.third) =
      (r6BankActualMiddle s j,r6BankCore s j,(r6NestedThird s i).val) :=
  r6_bank_descriptor s j

theorem r6_nested_physical_third (s : Fin 11) (j : Fin 27) :
    r6PhysicalThird (r6NestedSlots s) j=r6NestedThird s j := by
  have h := r6_bank_descriptor' s ((r6ActualBankEquiv s).symm j)
  dsimp only at h
  rw [Equiv.apply_symm_apply] at h
  exact Fin.ext (congrArg (fun z : Option ℕ × Option (ℕ × ℕ) × ℕ => z.2.2) h)

private theorem r6_mid_unit (E3 : R6E3) (E4 : R6E4) (F : Frames) (x : Params→ℂ)
    (s : Fin 39) (j : Fin 27) (p : Fin 593)
    (hp : (r6PhysicalRow s j).middle=some p.val) :
    r6PhysicalMid E3 E4 F x s j=midRaw x p := by
  let go (r : R6Desc) (h : r.valid) (he : r.middle=some p.val) :
      r6PhysicalMidAt E3 E4 F x r h=midRaw x p := by
    cases r with
    | unit m e => exact congrArg (midRaw x) (Fin.ext (Option.some.inj he))
    | combo i t k e => contradiction
  exact go _ _ hp

private theorem r6_mid_core (E3 : R6E3) (E4 : R6E4) (F : Frames) (x : Params→ℂ)
    (s : Fin 39) (j : Fin 27) (i : ℕ) (k : Fin 13)
    (hc : (r6PhysicalRow s j).core=some (i,k.val)) :
    r6PhysicalMid E3 E4 F x s j=
      (if i=3 then r6Core3 E3 (midRaw x) (Hc F x 4) k
       else r6Core4 E4 (midRaw x) (Hc F x 5) k) := by
  let go (r : R6Desc) (h : r.valid) (hc' : r.core=some (i,k.val)) :
      r6PhysicalMidAt E3 E4 F x r h=
        (if i=3 then r6Core3 E3 (midRaw x) (Hc F x 4) k
         else r6Core4 E4 (midRaw x) (Hc F x 5) k) := by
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
private theorem r6_core_eval (D : R6Frame) (E3 : R6E3) (E4 : R6E4) (x : Params→ℂ)
    (s : Fin 11) (k : Fin 13) :
    let X := r6EmbeddingData s
    let B := r6FrozenLabels X (r6_embedding_ok s)
    let y := midRaw x
    vecMul (coreMask X.cutoff (donorFrame (r6FixedE E3 E4 s)
      (labels y B.donor*literalHeadQuotient (b:=66) (s:=X.s) (r6FixedS D s)
        (labels y B.successor)) k)) (labels y B.donor) =
      if X.base=118 then
        r6Core3 E3 y (Hc (r6Frames D) x 4) k
      else
        r6Core4 E4 y (Hc (r6Frames D) x 5) k := by
  rw [common_Hc_eval (r6Frames D) x 4, common_Hc_eval (r6Frames D) x 5]
  fin_cases s <;> rfl

set_option maxHeartbeats 1200000 in
theorem r6_bank_physical_eval (D : R6Frame) (E3 : R6E3) (E4 : R6E4) (x : Params→ℂ)
    (s : Fin 11) (j : R6ActualBank s) :
    r6BankRawEval s (r6FixedS D s) (r6FixedE E3 E4 s) x j =
      r6PhysicalMid E3 E4 (r6Frames D) x (r6NestedSlots s) (r6ActualBankEquiv s j) := by
  have hb := r6_bank_descriptor' s j
  dsimp only at hb
  have hm := congrArg (fun z : Option ℕ × Option (ℕ × ℕ) × ℕ => z.1) hb
  have hc := congrArg (fun z : Option ℕ × Option (ℕ × ℕ) × ℕ => z.2.1) hb
  dsimp only at hm hc
  let X := r6EmbeddingData s
  let h := r6_embedding_ok s
  let B := r6FrozenLabels X h
  let y := midRaw x
  change (fun k => eval x (nestedRow B (r6FixedS D s) (r6FixedE E3 E4 s)
    (r6UnitsEmb X h) (r6SurvivesEmb X h) X.cutoff j k)) = _
  have hread := eval_nestedRow B (r6FixedS D s) (r6FixedE E3 E4 s)
    (r6UnitsEmb X h) (r6SurvivesEmb X h) X.cutoff y j
  change (fun k => eval x (nestedRow B (r6FixedS D s) (r6FixedE E3 E4 s)
    (r6UnitsEmb X h) (r6SurvivesEmb X h) X.cutoff j k)) = _ at hread
  rw [hread]
  rcases j with (j|j)|(j|j)
  · change vecMul (Pi.single (r6UnitsEmb X h j) 1) (labels y B.donor)=_
    rw [Matrix.single_one_vecMul]
    change y (B.donor (r6UnitsEmb X h j))=_
    exact (r6_mid_unit E3 E4 (r6Frames D) x _ _ (B.donor (r6UnitsEmb X h j)) hm).symm
  · let k := r6SurvivesEmb X h j
    change vecMul (coreMask X.cutoff (donorFrame (r6FixedE E3 E4 s) _ k)) (labels y B.donor)=_
    rw [r6_core_eval D E3 E4 x s k]
    have hh := (r6_mid_core E3 E4 (r6Frames D) x _ _ (if X.base=118 then 3 else 4) k hc).symm
    change (if X.base=118 then r6Core3 E3 (midRaw x) (Hc (r6Frames D) x 4) k else
      r6Core4 E4 (midRaw x) (Hc (r6Frames D) x 5) k)=_
    by_cases h0 : X.base=118
    · rw [if_pos h0]
      simpa only [if_pos h0, if_pos (rfl : (3:ℕ)=3), if_true] using hh
    · rw [if_neg h0]
      simpa only [if_neg h0, if_neg (by decide : (4:ℕ)≠3)] using hh
  · change y (B.ordinary j)=_
    exact (r6_mid_unit E3 E4 (r6Frames D) x _ _ (B.ordinary j) hm).symm
  · change y (B.successor (B.reserved j))=_
    exact (r6_mid_unit E3 E4 (r6Frames D) x _ _ (B.successor (B.reserved j)) hm).symm

theorem r6_nested_physical_eval (D : R6Frame) (E3 : R6E3) (E4 : R6E4) (x : Params→ℂ)
    (s : Fin 11) (j : Fin 27) :
    vecMul (r6PhysicalMid E3 E4 (r6Frames D) x (r6NestedSlots s) j)
      (literalHeadQuotient (s:=39) (b:=66) D (labels (midRaw x) (lab roster 6))) =
      ((r6NestedLiteral s (r6FixedS D s) D (r6FixedE E3 E4 s)).map (eval x)).col j := by
  have h := r6_bank_physical_eval D E3 E4 x s ((r6ActualBankEquiv s).symm j)
  rw [Equiv.apply_symm_apply] at h
  rw [←h]
  exact r6_nested_middle_projected s (r6FixedS D s) D (r6FixedE E3 E4 s) x j

#print axioms r6_bank_descriptor
#print axioms r6_nested_physical_eval
end
end RectangularH3.SmallWide.Split177
