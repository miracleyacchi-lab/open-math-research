import SplitR1NestedReadback168
import SplitReceiver1NestedThird168
import SplitOrdinary161

namespace RectangularH3.SmallWide.Split169
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.Packet.Star
open RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split153 RectangularH3.SmallWide.Split154
open RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split158.Pilot
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split161 RectangularH3.SmallWide.Split163
open RectangularH3.SmallWide.Split167 RectangularH3.SmallWide.Split168
noncomputable section

def tail14 (t : Fin 6) : Fin (tails 14) := ⟨t.val,by change t.val<12; have := t.isLt; omega⟩
def tail14e : Fin (tails 14) := ⟨9,by decide⟩
def tail13 (t : Fin 4) : Fin (tails 13) := ⟨6+t.val,by change 6+t.val<10; have := t.isLt; omega⟩

private theorem own14_eq {base n : ℕ} (hl : 79≤base) (hh : base+n≤553) :
    (labels14 base n hl hh).own=lab roster 14 := by
  apply Function.Embedding.ext
  intro i
  exact Fin.ext ((roster_number 14 i).symm)

private theorem own13_eq {base n : ℕ} (hl : 79≤base) (hh : base+n≤513) :
    (labels13 base n hl hh).own=lab roster 13 := by
  apply Function.Embedding.ext
  intro i
  exact Fin.ext ((roster_number 13 i).symm)

private theorem own14_reg (t : Fin 6) : (reg14 t).own=lab roster 14 := own14_eq _ _
private theorem own14_exc : exc14.own=lab roster 14 := own14_eq _ _
private theorem own13_reg (t : Fin 4) : (reg13 t).own=lab roster 13 := own13_eq _ _

theorem eval14_label (t : Fin 6) :
    r1NestedEval (.inl t)=lab roster 14 (evalAt 14 (by decide) (tail14 t)) := by
  change (reg14 t).own _=_
  rw [own14_reg]
  rfl

theorem eval14e_label :
    r1NestedEval (.inr (.inl ()))=lab roster 14 (evalAt 14 (by decide) tail14e) := by
  change exc14.own 23=_
  rw [own14_exc]
  rfl

theorem eval13_label (t : Fin 4) :
    r1NestedEval (.inr (.inr t))=lab roster 13 (evalAt 13 (by decide) (tail13 t)) := by
  change (reg13 t).own _=_
  rw [own13_reg]
  apply (lab roster 13).injective.eq_iff.mpr
  apply Fin.ext
  change 21+t.val=15+(6+t.val)
  omega

theorem literal_unit_value {s d u v n : ℕ} (B : Labels s n)
    (S : Fin s ⊕ Fin (66-s) ≃ Fin 66) (E : Fin (66-s) ⊕ Fin d ≃ Fin 40)
    (U : Fin u ↪ Fin 40) (V : Fin v ↪ Fin d) (w : ℕ) (y : ListOf 593 66) (j : Fin u) :
    (fun i => eval (fun p => y p.1 p.2) (literal B S E U V w (.inl (.inl j)) i)) =
      y (B.own (U j)) := by
  rw [eval_literal]
  change vecMul (Pi.single (U j) 1) (labels y B.own)=_
  rw [Matrix.single_one_vecMul]
  rfl

theorem literal_completion_value {s d u v n : ℕ} (B : Labels s n)
    (S : Fin s ⊕ Fin (66-s) ≃ Fin 66) (E : Fin (66-s) ⊕ Fin d ≃ Fin 40)
    (U : Fin u ↪ Fin 40) (V : Fin v ↪ Fin d) (w : ℕ) (y : ListOf 593 66) (j : Fin n) :
    (fun i => eval (fun p => y p.1 p.2) (literal B S E U V w (.inr j) i)) =
      y (B.completion j) := by
  rw [eval_literal]

/-- Earliest unit prefix followed by actual evaluation unit, masked
core rows, and 12 completion rows for seats 6--11. -/
theorem all_nested_14_regular (t : Fin 6) (S : S0) (E : D14)
    (hE : ∀ j,outPart E j=free14 j)
    (y : ListOf 593 66) (z : ListOf 593 118)
    (hH : QuotientSplit (labels y (lab roster 0))
      (literalHeadQuotient (s:=39) (b:=66) S (labels y (lab roster 0))))
    (hd : ((labels y (lab roster 14)*literalHeadQuotient (s:=39) (b:=66) S
      (labels y (lab roster 0))).submatrix (inPart E) id).det≠0)
    (j : Index (t.val+1) (13-t.val) 12) :
    box (axis (1:Fin 15))
      (fun i => eval (fun p => y p.1 p.2)
        (literal (reg14 t) S E (units14 t) (survives14 t) 14 j i))
      (z (Sum.elim (fun _ => r1NestedEval (.inl t)) (reg14 t).completion j)) ∈
      sameRaw roster next address y z := by
  rcases j with (j|j)|j
  · rw [literal_unit_value]
    change box (axis (1:Fin 15)) (y ((reg14 t).own (units14 t j)))
      (z (r1NestedEval (.inl t))) ∈ _
    rw [own14_reg,eval14_label]
    by_cases hj : j.val<t.val
    · let k : Fin (tail14 t).val := ⟨j.val,hj⟩
      have he : units14 t j=earlierAt 14 (by decide) (tail14 t) k := Fin.ext rfl
      rw [he]
      exact middle_earlier14_origin y z _ hH E hE hd (tail14 t) k
        (by change j.val<6; have := t.isLt; omega)
    · have he : units14 t j=evalAt 14 (by decide) (tail14 t) := by
        apply Fin.ext
        change 14+j.val=14+t.val
        have := j.isLt
        omega
      rw [he]
      exact ordinary_split_row _ _ _ _ _ _ _ _ _
  · change box (axis (1:Fin 15)) _ (z (r1NestedEval (.inl t))) ∈ _
    rw [eval14_label]
    exact literal_core14_regular t j S E hE y z hH
  · rw [literal_completion_value]
    exact ordinary_split_row _ _ _ _ _ _ _ _ _

/-- Seat 12: the six delivered pure labels skip the three other earlier
tail labels. Their vanishing is still used by the four core rows. -/
theorem all_nested_14_exception (S : S0) (E : D14)
    (hE : ∀ j,outPart E j=free14 j)
    (y : ListOf 593 66) (z : ListOf 593 118)
    (hH : QuotientSplit (labels y (lab roster 0))
      (literalHeadQuotient (s:=39) (b:=66) S (labels y (lab roster 0))))
    (hd : ((labels y (lab roster 14)*literalHeadQuotient (s:=39) (b:=66) S
      (labels y (lab roster 0))).submatrix (inPart E) id).det≠0)
    (j : Index 7 4 15) :
    box (axis (1:Fin 15))
      (fun i => eval (fun p => y p.1 p.2)
        (literal exc14 S E units14Exc survives14Exc 14 j i))
      (z (Sum.elim (fun _ => r1NestedEval (.inr (.inl ()))) exc14.completion j)) ∈
      sameRaw roster next address y z := by
  rcases j with (j|j)|j
  · rw [literal_unit_value]
    change box (axis (1:Fin 15)) (y (exc14.own (units14Exc j)))
      (z (r1NestedEval (.inr (.inl ())))) ∈ _
    rw [own14_exc,eval14e_label]
    by_cases hj : j.val<6
    · let k : Fin tail14e.val := ⟨j.val,by change j.val<9; omega⟩
      have he : units14Exc j=earlierAt 14 (by decide) tail14e k := by
        apply Fin.ext
        change (if j.val<6 then 14+j.val else 23)=14+j.val
        rw [if_pos hj]
      rw [he]
      exact middle_earlier14_origin y z _ hH E hE hd tail14e k hj
    · have he : units14Exc j=evalAt 14 (by decide) tail14e := by
        apply Fin.ext
        change (if j.val<6 then 14+j.val else 23)=23
        rw [if_neg hj]
      rw [he]
      exact ordinary_split_row _ _ _ _ _ _ _ _ _
  · change box (axis (1:Fin 15)) _ (z (r1NestedEval (.inr (.inl ())))) ∈ _
    rw [eval14e_label]
    exact literal_core14_exception j S E hE y z hH
  · rw [literal_completion_value]
    exact ordinary_split_row _ _ _ _ _ _ _ _ _

theorem all_nested_13_regular (t : Fin 4) (S : S14) (E : D13)
    (hE : ∀ j,outPart E j=free13 j)
    (y : ListOf 593 66) (z : ListOf 593 118)
    (hH : QuotientSplit (labels y (lab roster 14))
      (literalHeadQuotient (s:=40) (b:=66) S (labels y (lab roster 14))))
    (hd : ((labels y (lab roster 13)*literalHeadQuotient (s:=40) (b:=66) S
      (labels y (lab roster 14))).submatrix (inPart E) id).det≠0)
    (j : Index (t.val+1) (8-t.val) 17) :
    box (axis (1:Fin 15))
      (fun i => eval (fun p => y p.1 p.2)
        (literal (reg13 t) S E (units13 t) (survives13 t) 15 j i))
      (z (Sum.elim (fun _ => r1NestedEval (.inr (.inr t))) (reg13 t).completion j)) ∈
      sameRaw roster next address y z := by
  rcases j with (j|j)|j
  · rw [literal_unit_value]
    change box (axis (1:Fin 15)) (y ((reg13 t).own (units13 t j)))
      (z (r1NestedEval (.inr (.inr t)))) ∈ _
    rw [own13_reg,eval13_label]
    by_cases hj : j.val<t.val
    · let k : Fin (tail13 t).val := ⟨6+j.val,by change 6+j.val<6+t.val; omega⟩
      have he : units13 t j=earlierAt 13 (by decide) (tail13 t) k := by
        apply Fin.ext
        change 21+j.val=15+(6+j.val)
        omega
      rw [he]
      exact middle_earlier13_origin y z _ hH E hE hd (tail13 t) k
        (by change 6≤6+j.val; omega)
    · have he : units13 t j=evalAt 13 (by decide) (tail13 t) := by
        apply Fin.ext
        change 21+j.val=15+(6+t.val)
        have := j.isLt
        omega
      rw [he]
      exact ordinary_split_row _ _ _ _ _ _ _ _ _
  · change box (axis (1:Fin 15)) _ (z (r1NestedEval (.inr (.inr t)))) ∈ _
    rw [eval13_label]
    exact literal_core13_regular t j S E hE y z hH
  · rw [literal_completion_value]
    exact ordinary_split_row _ _ _ _ _ _ _ _ _

/-- Literal middle vector in matrix column order for the receiver-1
nested families, with no local specialization substituted. -/
def r1NestedMiddle (S : S0) (S' : S14) (E : D14) (E' : D13)
    (y : ListOf 593 66) : Tag → Fin 26 → Coords 66
  | .inl t,j => fun i => eval (fun p => y p.1 p.2)
      (literal (reg14 t) S E (units14 t) (survives14 t) 14 ((axes14 t).symm j) i)
  | .inr (.inl _),j => fun i => eval (fun p => y p.1 p.2)
      (literal exc14 S E units14Exc survives14Exc 14 (axes14Exc.symm j) i)
  | .inr (.inr t),j => fun i => eval (fun p => y p.1 p.2)
      (literal (reg13 t) S' E' (units13 t) (survives13 t) 15 ((axes13 t).symm j) i)

/-- All 286 actual nested receiver-1 rows on the same arbitrary raw
mark tuple, with the exact frozen third labels. -/
theorem r1_nested_origin (S : S0) (S' : S14) (E : D14) (E' : D13)
    (hE : ∀ j,outPart E j=free14 j) (hE' : ∀ j,outPart E' j=free13 j)
    (y : ListOf 593 66) (z : ListOf 593 118)
    (hH0 : QuotientSplit (labels y (lab roster 0))
      (literalHeadQuotient (s:=39) (b:=66) S (labels y (lab roster 0))))
    (hH14 : QuotientSplit (labels y (lab roster 14))
      (literalHeadQuotient (s:=40) (b:=66) S' (labels y (lab roster 14))))
    (hd14 : ((labels y (lab roster 14)*literalHeadQuotient (s:=39) (b:=66) S
      (labels y (lab roster 0))).submatrix (inPart E) id).det≠0)
    (hd13 : ((labels y (lab roster 13)*literalHeadQuotient (s:=40) (b:=66) S'
      (labels y (lab roster 14))).submatrix (inPart E') id).det≠0)
    (t : Tag) (j : Fin 26) :
    box (axis (1:Fin 15)) (r1NestedMiddle S S' E E' y t j) (z (r1NestedThird t j)) ∈
      sameRaw roster next address y z := by
  rcases t with t|_|t
  · exact all_nested_14_regular t S E hE y z hH0 hd14 ((axes14 t).symm j)
  · exact all_nested_14_exception S E hE y z hH0 hd14 (axes14Exc.symm j)
  · exact all_nested_13_regular t S' E' hE' y z hH14 hd13 ((axes13 t).symm j)


private theorem recv14_eq {base n : ℕ} (hl : 79≤base) (hh : base+n≤553) :
    (labels14 base n hl hh).recv=lab roster 1 := by
  apply Function.Embedding.ext
  intro i
  exact Fin.ext ((roster_number 1 i).symm)

private theorem recv13_eq {base n : ℕ} (hl : 79≤base) (hh : base+n≤513) :
    (labels13 base n hl hh).recv=lab roster 1 := by
  apply Function.Embedding.ext
  intro i
  exact Fin.ext ((roster_number 1 i).symm)

theorem r1_nested_middle_projected
    (R : Rec) (S : S0) (S' : S14) (E : D14) (E' : D13)
    (x : RawVar 593 66→ℂ) (t : Tag) (j : Fin 26) :
    let y : ListOf 593 66 := fun l i => x (l,i)
    vecMul (r1NestedMiddle S S' E E' y t j)
      (literalHeadQuotient (s:=40) (b:=66) R (labels y (lab roster 1))) =
        ((receiver1Nested R S S' E E' t).map (eval x)).col j := by
  dsimp only
  rcases t with u|_|u
  · simp only [r1NestedMiddle,receiver1Nested]
    have h := nestedMatrix_col_literal (reg14 u) R S E (units14 u) (survives14 u) 14
      (axes14 u) x j
    dsimp only at h
    have he : (reg14 u).recv=lab roster 1 := recv14_eq _ _
    rwa [he] at h
  · simp only [r1NestedMiddle,receiver1Nested]
    have h := nestedMatrix_col_literal exc14 R S E units14Exc survives14Exc 14 axes14Exc x j
    dsimp only at h
    have he : exc14.recv=lab roster 1 := recv14_eq _ _
    rwa [he] at h
  · simp only [r1NestedMiddle,receiver1Nested]
    have h := nestedMatrix_col_literal (reg13 u) R S' E' (units13 u) (survives13 u) 15
      (axes13 u) x j
    dsimp only at h
    have he : (reg13 u).recv=lab roster 1 := recv13_eq _ _
    rwa [he] at h

/-- The exact pair in the receiver-1 polynomial span, from the same
raw physical origin and the fixed full receiver-1 third assignment. -/
theorem r1_nested_pair
    (R : Rec) (S : S0) (S' : S14) (E : D14) (E' : D13)
    (x : RawVar 593 66→ℂ) (z : ListOf 593 118) (G : Matrix (Fin 118) (Fin 39) ℂ)
    (hz : ∀ q : Exterior roster next 1, vecMul (z q.val) G=axis (thirdAssigned 1 q.val))
    (t : Tag) (j : Fin 26) :
    let y : ListOf 593 66 := fun l i => x (l,i)
    pair (vecMul (r1NestedMiddle S S' E E' y t j)
      (literalHeadQuotient (s:=40) (b:=66) R (labels y (lab roster 1))))
      (vecMul (z (r1NestedThird t j)) G) =
        pair (((receiver1Nested R S S' E E' t).map (eval x)).col j) (axis (actualSlot t)) := by
  exact congrArg₂ pair (r1_nested_middle_projected R S S' E E' x t j)
    (r1_nested_third_of_full z G hz t j)

#print axioms r1_nested_middle_projected
#print axioms r1_nested_pair

#print axioms all_nested_14_regular
#print axioms all_nested_14_exception
#print axioms all_nested_13_regular
#print axioms r1_nested_origin
end
end RectangularH3.SmallWide.Split169
