import SplitR2PhysicalBankBind172
import SplitR2BankRank172

namespace RectangularH3.SmallWide.Split173
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split159.Pilot RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split167
open RectangularH3.SmallWide.Split169 RectangularH3.SmallWide.Split171
open RectangularH3.SmallWide.Split172
noncomputable section

private theorem shape0 (s : Fin 12) : (r2EmbeddingData s).base=0 →
    (r2EmbeddingData s).m=39 ∧ (r2EmbeddingData s).s=40 ∧
    (r2EmbeddingData s).succBase=39 ∧ (r2EmbeddingData s).cutoff=26 := by
  fin_cases s <;> decide +kernel

private theorem shape14 (s : Fin 12) : (r2EmbeddingData s).base≠0 →
    (r2EmbeddingData s).m=40 ∧ (r2EmbeddingData s).s=39 ∧
    (r2EmbeddingData s).base=553 ∧ (r2EmbeddingData s).succBase=0 ∧
    (r2EmbeddingData s).cutoff=14 := by
  fin_cases s <;> decide +kernel

/-- A homogeneous reindexing of the actual cyclic successor frame.
Only dimensions are transported; the physical chart is unchanged. -/
def r2CanonicalS (F : Frames) (s : Fin 12) : R2FrozenSuccessorFrame s :=
  if h : (r2EmbeddingData s).base=0 then
    cast (congrArg (fun n : ℕ => (Fin n ⊕ Fin (66-n) ≃ Fin 66))
      (shape0 s h).2.1.symm) (F 1)
  else
    cast (congrArg (fun n : ℕ => (Fin n ⊕ Fin (66-n) ≃ Fin 66))
      (shape14 s h).2.1.symm) (F 0)

/-- The two fixed physical donor frames, reindexed into the table
dimensions, not independently chosen for different seats. -/
def r2CanonicalE (E0 : D0) (E14 : D14) (s : Fin 12) : R2FrozenDonorFrame s :=
  if h : (r2EmbeddingData s).base=0 then
    cast (congrArg₂ (fun n k : ℕ => (Fin (66-n) ⊕ Fin 13 ≃ Fin k))
      (shape0 s h).2.1.symm (shape0 s h).1.symm) E0
  else
    cast (congrArg₂ (fun n k : ℕ => (Fin (66-n) ⊕ Fin 13 ≃ Fin k))
      (shape14 s h).2.1.symm (shape14 s h).1.symm) E14

def r2BankRawEval (E0 : D0) (E14 : D14) (F : Frames) (x : Params→ℂ)
    (s : Fin 12) (j : R2ActualBank s) : Coords 66 :=
  let X := r2EmbeddingData s
  let h := r2_embedding_ok s
  fun k => eval x (nestedRow (r2FrozenLabels X h) (r2CanonicalS F s)
    (r2CanonicalE E0 E14 s) (r2UnitsEmb X h) (r2SurvivesEmb X h) X.cutoff j k)

private theorem r2_core_eval_row (E0 : D0) (E14 : D14) (F : Frames) (x : Params→ℂ)
    (s : Fin 12) (k : Fin 13) :
    let X := r2EmbeddingData s
    let B := r2FrozenLabels X (r2_embedding_ok s)
    let y := midRaw x
    vecMul (coreMask X.cutoff (donorFrame (r2CanonicalE E0 E14 s)
      (labels y B.donor*literalHeadQuotient (b:=66) (s:=X.s) (r2CanonicalS F s)
        (labels y B.successor)) k)) (labels y B.donor) =
      if X.base=0 then
        r2_core0 E0 y (Hc F x 1) k
      else
        r2_core14 E14 y (Hc F x 0) k := by
  rw [Hc_read F x 1,Hc_read F x 0]
  fin_cases s <;> rfl

private theorem r2_physical_unit_eq (E0 : D0) (E14 : D14) (F : Frames) (x : Params→ℂ)
    (s : Fin 12) (j : Fin 27) (p : Fin 593)
    (hp : r2NestedUnitLabel s j=some p.val) :
    r2NestedLiteralMid E0 E14 F x s j=midRaw x p := by
  unfold r2NestedLiteralMid
  split
  · rename_i n hn
    have h : n=p.val := Option.some.inj (hn.symm.trans hp)
    exact congrArg (midRaw x) (Fin.ext h)
  · rename_i hn
    rw [hp] at hn
    contradiction

private theorem r2_physical_core_eq (E0 : D0) (E14 : D14) (F : Frames) (x : Params→ℂ)
    (s : Fin 12) (j : Fin 27) (i h : ℕ) (k : Fin 13)
    (hu : r2NestedUnitLabel s j=none) (hc : r2CoreLabel s j=some (i,h,k.val)) :
    r2NestedLiteralMid E0 E14 F x s j=
      (if i=0 then r2_core0 E0 (midRaw x) (Hc F x 1) k else r2_core14 E14 (midRaw x) (Hc F x 0) k) := by
  unfold r2NestedLiteralMid
  split
  · rename_i n hn
    rw [hu] at hn
    contradiction
  · split
    · rename_i i' h' k' hc'
      have he := Option.some.inj (hc'.symm.trans hc)
      injection he with h₁ h₂
      injection h₂ with h₃ h₄
      subst i'; subst h'; subst k'
      rfl
    · rename_i hn
      rw [hc] at hn
      contradiction

/-- Exact raw polynomial row equals the physical middle vector, with
all receipt ordering and owner-reindex data accounted for. -/
theorem r2_bank_raw_eval_eq (E0 : D0) (E14 : D14) (F : Frames) (x : Params→ℂ)
    (s : Fin 12) (j : R2ActualBank s) :
    r2BankRawEval E0 E14 F x s j=
      r2NestedLiteralMid E0 E14 F x s (r2ActualBankEquiv s j) := by
  have hbind := r2_bank_physical_equiv s j
  let X := r2EmbeddingData s
  let h := r2_embedding_ok s
  let B := r2FrozenLabels X h
  let y := midRaw x
  change (fun k => eval x (nestedRow B (r2CanonicalS F s) (r2CanonicalE E0 E14 s)
    (r2UnitsEmb X h) (r2SurvivesEmb X h) X.cutoff j k)) = _
  have hread := eval_nestedRow B (r2CanonicalS F s) (r2CanonicalE E0 E14 s)
    (r2UnitsEmb X h) (r2SurvivesEmb X h) X.cutoff y j
  change (fun k => eval x (nestedRow B (r2CanonicalS F s) (r2CanonicalE E0 E14 s)
    (r2UnitsEmb X h) (r2SurvivesEmb X h) X.cutoff j k)) = _ at hread
  rw [hread]
  rcases j with (j|j)|(j|j)
  · change vecMul (Pi.single (r2UnitsEmb X h j) 1) (labels y B.donor)=_
    rw [Matrix.single_one_vecMul]
    change y (B.donor (r2UnitsEmb X h j))=_
    exact (r2_physical_unit_eq E0 E14 F x s _
      (B.donor (r2UnitsEmb X h j)) hbind.1.symm).symm
  · let k := r2SurvivesEmb X h j
    change vecMul (coreMask X.cutoff (donorFrame (r2CanonicalE E0 E14 s) _
      k)) (labels y B.donor)=_
    rw [r2_core_eval_row E0 E14 F x s k]
    have hh := (r2_physical_core_eq E0 E14 F x s _ (if X.base=0 then 0 else 14)
      X.survivors.head! k hbind.1.symm hbind.2.symm).symm
    change (if X.base=0 then r2_core0 E0 (midRaw x) (Hc F x 1) k else
      r2_core14 E14 (midRaw x) (Hc F x 0) k)=_
    by_cases h0 : X.base=0
    · rw [if_pos h0]
      simpa only [if_pos h0, if_pos (rfl : (0:ℕ)=0), if_true] using hh
    · rw [if_neg h0]
      simpa only [if_neg h0, if_neg (by decide : (14:ℕ)≠0)] using hh
  · change y (B.ordinary j)=_
    exact (r2_physical_unit_eq E0 E14 F x s _ (B.ordinary j) hbind.1.symm).symm
  · change y (B.successor (B.reserved j))=_
    exact (r2_physical_unit_eq E0 E14 F x s _ (B.successor (B.reserved j)) hbind.1.symm).symm

/-- The same equality directly in the archive's Fin 27 order. -/
theorem r2_nested_raw_eval_eq (E0 : D0) (E14 : D14) (F : Frames) (x : Params→ℂ)
    (s : Fin 12) (j : Fin 27) :
    r2BankRawEval E0 E14 F x s ((r2ActualBankEquiv s).symm j)=
      r2NestedLiteralMid E0 E14 F x s j := by
  have h := r2_bank_raw_eval_eq E0 E14 F x s ((r2ActualBankEquiv s).symm j)
  rwa [Equiv.apply_symm_apply] at h

private theorem r2_receiver_labels (s : Fin 12) :
    (r2FrozenLabels (r2EmbeddingData s) (r2_embedding_ok s)).receiver=lab roster 2 := by
  apply Function.Embedding.ext
  intro i
  exact Fin.ext ((roster_number 2 i).symm)

/-- Literal evaluated middle column on the same physical raw tuple,
with neither a local witness nor a re-ordered archive column substituted. -/
theorem r2_nested_middle_projected (E0 : D0) (E14 : D14) (F : Frames) (x : Params→ℂ)
    (D : R2FrozenReceiverFrame) (s : Fin 12) (j : Fin 27) :
    vecMul (r2NestedLiteralMid E0 E14 F x s j)
      (literalHeadQuotient (s:=39) (b:=66) D (labels (midRaw x) (lab roster 2))) =
      ((r2NestedLiteral s (r2CanonicalS F s) D (r2CanonicalE E0 E14 s)).map (eval x)).col j := by
  rw [← r2_nested_raw_eval_eq E0 E14 F x s j]
  have h := frozen_nested_column
    (r2FrozenLabels (r2EmbeddingData s) (r2_embedding_ok s)) (r2CanonicalS F s) D
    (r2CanonicalE E0 E14 s) (r2UnitsEmb (r2EmbeddingData s) (r2_embedding_ok s))
    (r2SurvivesEmb (r2EmbeddingData s) (r2_embedding_ok s))
    (r2EmbeddingData s).cutoff (r2ActualBankEquiv s) x j
  dsimp only at h
  rw [r2_receiver_labels] at h
  exact h

#print axioms r2_bank_raw_eval_eq
#print axioms r2_nested_raw_eval_eq
#print axioms r2_nested_middle_projected
end
end RectangularH3.SmallWide.Split173
