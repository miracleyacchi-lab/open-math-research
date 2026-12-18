import SplitReceiver1Origin167

namespace RectangularH3.SmallWide.Split167
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split153 RectangularH3.SmallWide.Split154
open RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split158.Pilot
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split160
noncomputable section

set_option maxRecDepth 4000 in
/-- Exact projected column of any nested seat in literal raw polynomial
coordinates, not merely the rank witness used to specialize it. -/
theorem nestedMatrix_col_literal {s d u v n : ℕ} (B : Labels s n) (R : Rec)
    (S : Fin s ⊕ Fin (66-s) ≃ Fin 66) (E : Fin (66-s) ⊕ Fin d ≃ Fin 40)
    (U : Fin u ↪ Fin 40) (V : Fin v ↪ Fin d) (w : ℕ) (J : Index u v n ≃ Fin 26)
    (p : RawVar 593 66 → ℂ) (j : Fin 26) :
    let y : ListOf 593 66 := fun h i => p (h,i)
    vecMul (fun i => eval p (literal B S E U V w (J.symm j) i))
      (literalHeadQuotient (s:=40) (b:=66) R (labels y B.recv)) =
      ((nestedMatrix B R S E U V w J).map (eval p)).col j := by
  let y : ListOf 593 66 := fun h i => p (h,i)
  let F := literalHeadQuotient (s:=40) (b:=66) R (labels y B.recv)
  let G : Matrix (Fin 66) (Fin 26) P := polyHead (s:=40) (b:=66) R (markRows B.recv)
  let z := literal B S E U V w (J.symm j)
  have hg : G.map (eval p)=F := by
    unfold G F
    rw [eval_polyHead,read_marks B.recv y]
  dsimp only
  funext i
  simp only [Matrix.col_apply,Matrix.map_apply,nestedMatrix]
  have he := congrArg (fun Q : Matrix (Fin 66) (Fin 26) ℂ => vecMul (eval p ∘ z) Q i) hg
  exact he.symm.trans (congrFun (map_vecMul_cleared (I:=Fin 66) (J:=Fin 26) (eval p) z G).symm i)

private theorem labels14_own {base n : ℕ} (hl : 79≤base) (hh : base+n≤553) :
    (labels14 base n hl hh).own=lab roster 14 := by
  apply Function.Embedding.ext
  intro i
  apply Fin.ext
  change 553+i.val=(roster ⟨14,i⟩).val
  exact (roster_number 14 i).symm

private theorem labels14_successor {base n : ℕ} (hl : 79≤base) (hh : base+n≤553) :
    (labels14 base n hl hh).successor=lab roster 0 := by
  apply Function.Embedding.ext
  intro i
  apply Fin.ext
  change 0+i.val=(roster ⟨0,i⟩).val
  exact (roster_number 0 i).symm

private theorem labels13_own {base n : ℕ} (hl : 79≤base) (hh : base+n≤513) :
    (labels13 base n hl hh).own=lab roster 13 := by
  apply Function.Embedding.ext
  intro i
  apply Fin.ext
  change 513+i.val=(roster ⟨13,i⟩).val
  exact (roster_number 13 i).symm

private theorem labels13_successor {base n : ℕ} (hl : 79≤base) (hh : base+n≤513) :
    (labels13 base n hl hh).successor=lab roster 14 := by
  apply Function.Embedding.ext
  intro i
  apply Fin.ext
  change 553+i.val=(roster ⟨14,i⟩).val
  exact (roster_number 14 i).symm

/-- An exact structural check at the level of the polynomial middle
row for every surviving core column in owner 14's six prefix seats. -/
theorem literal_core14_regular
    (t : Fin 6) (j : Fin (13-t.val))
    (S : S0) (E : D14) (hE : ∀ j,outPart E j=free14 j)
    (y : ListOf 593 66) (z : ListOf 593 118)
    (hH : QuotientSplit (labels y (lab roster 0))
      (literalHeadQuotient (s:=39) (b:=66) S (labels y (lab roster 0)))) :
    box (axis (1:Fin 15))
      (fun i => eval (fun p => y p.1 p.2)
        (literal (reg14 t) S E (units14 t) (survives14 t) 14 (.inl (.inr j)) i))
      (z (lab roster 14 (evalAt 14 (by decide) ⟨t.val,by have := t.isLt; change t.val<12; omega⟩))) ∈
          sameRaw roster next address y z := by
  rw [eval_literal]
  have h14 : (reg14 t).own=lab roster 14 := labels14_own _ _
  have hs : (reg14 t).successor=lab roster 0 := labels14_successor _ _
  simp only [h14,hs]
  exact middle_core14_origin y z _ hH E hE ⟨t.val,by have := t.isLt; change t.val<12; omega⟩
    (Or.inl t.isLt) (survives14 t j) (by change t.val≤t.val+j.val; omega)

theorem literal_core14_exception
    (j : Fin 4)
    (S : S0) (E : D14) (hE : ∀ j,outPart E j=free14 j)
    (y : ListOf 593 66) (z : ListOf 593 118)
    (hH : QuotientSplit (labels y (lab roster 0))
      (literalHeadQuotient (s:=39) (b:=66) S (labels y (lab roster 0)))) :
    box (axis (1:Fin 15))
      (fun i => eval (fun p => y p.1 p.2)
        (literal exc14 S E units14Exc survives14Exc 14 (.inl (.inr j)) i))
      (z (lab roster 14 (evalAt 14 (by decide) ⟨9,by decide⟩))) ∈ sameRaw roster next address y z := by
  rw [eval_literal]
  have h14 : exc14.own=lab roster 14 := labels14_own _ _
  have hs : exc14.successor=lab roster 0 := labels14_successor _ _
  simp only [h14,hs]
  exact middle_core14_origin y z _ hH E hE ⟨9,by decide⟩ (Or.inr rfl)
    (survives14Exc j) (by change 9≤9+j.val; omega)

theorem literal_core13_regular
    (t : Fin 4) (j : Fin (8-t.val))
    (S : S14) (E : D13) (hE : ∀ j,outPart E j=free13 j)
    (y : ListOf 593 66) (z : ListOf 593 118)
    (hH : QuotientSplit (labels y (lab roster 14))
      (literalHeadQuotient (s:=40) (b:=66) S (labels y (lab roster 14)))) :
    box (axis (1:Fin 15))
      (fun i => eval (fun p => y p.1 p.2)
        (literal (reg13 t) S E (units13 t) (survives13 t) 15 (.inl (.inr j)) i))
      (z (lab roster 13
        (evalAt 13 (by decide) ⟨6+t.val,by have := t.isLt; change 6+t.val<10; omega⟩))) ∈
          sameRaw roster next address y z := by
  rw [eval_literal]
  have h13 : (reg13 t).own=lab roster 13 := labels13_own _ _
  have hs : (reg13 t).successor=lab roster 14 := labels13_successor _ _
  simp only [h13,hs]
  exact middle_core13_origin y z _ hH E hE
    ⟨6+t.val,by have := t.isLt; change 6+t.val<10; omega⟩ (by change 6≤6+t.val; omega)
    (survives13 t j) (by change 6+t.val≤6+t.val+j.val; omega)

#print axioms nestedMatrix_col_literal
#print axioms literal_core14_regular
#print axioms literal_core14_exception
#print axioms literal_core13_regular
end
end RectangularH3.SmallWide.Split167
