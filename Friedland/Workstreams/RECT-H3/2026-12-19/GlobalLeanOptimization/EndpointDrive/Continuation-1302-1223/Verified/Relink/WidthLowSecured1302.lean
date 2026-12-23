import WidthRowCard1140
import Mathlib.Data.Matrix.ColumnRowPartitioned
namespace RectangularH3.WidthStep
open Matrix MvPolynomial
open scoped BigOperators

/-- This extra old-edge Y column is used only to certify that the
low row's conormal detects the original secured edge. It is not
included among the physical low-row columns. -/
noncomputable def securedYColumn1302 {E A B C : Type*} (e : E) :
    Matrix (RowIndex B C) Unit (MvPolynomial (WidthRaw E A B C) ℂ)
  | .inl b,_ => X (.inl (e,b))
  | .inr _,_ => 0

/-- The low row becomes full rank when its one missing direction is
supplied by the original secured Y column. The witness is obtained by
the existing row witness in one fewer B-coordinate, then embedding it
without altering or duplicating any old edge label. -/
theorem low_secured_y_rank1302 {E A B C : Type*}
    [Fintype E] [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq E] [DecidableEq A] (inc : A→E→Prop) [DecidableRel inc]
    (s : A→ℂ) (hs : Function.Injective s) (i : A) (e : E) (he : ¬ inc i e)
    (hD : Fintype.card B-Fintype.card {e // inc i e}+
       (Fintype.card C-Fintype.card {e // inc i e})+1≤Fintype.card A-1) :
    ∃ v : WidthRaw E A (Unit⊕B) C→ℂ,
      Function.Surjective
        ((Matrix.fromCols (rowMatrix1140 inc s i) (securedYColumn1302 e)).map (eval v)).mulVec := by
  classical
  obtain ⟨v,hv⟩ := row_surj_of_card1140 (B:=B) (C:=C) (inc:=inc) hs i hD
  let w : WidthRaw E A (Unit⊕B) C→ℂ := fun j=>match j with
    | .inl (f,.inl _) => if f=e then 1 else 0
    | .inl (f,.inr b) => v (.inl (f,b))
    | .inr (.inl (f,c)) => v (.inr (.inl (f,c)))
    | .inr (.inr (.inl (j,.inl _))) => 0
    | .inr (.inr (.inl (j,.inr b))) => v (.inr (.inr (.inl (j,b))))
    | .inr (.inr (.inr (j,c))) => v (.inr (.inr (.inr (j,c))))
  let P : RowIndex B C→RowIndex (Unit⊕B) C := Sum.elim (fun b=>.inl (.inr b)) Sum.inr
  let M := (rowMatrix1140 inc s i : Matrix (RowIndex (Unit⊕B) C) (RowCol E A) _).map (eval w)
  let M0 := (rowMatrix1140 inc s i : Matrix (RowIndex B C) (RowCol E A) _).map (eval v)
  let N := (securedYColumn1302 e : Matrix (RowIndex (Unit⊕B) C) Unit _).map (eval w)
  have hHead (j : RowCol E A) : M (.inl (.inl ())) j=0 := by
    rcases j with f|f|j
    · by_cases hf : inc i f
      · have hn : f≠e := fun h=>he (h ▸ hf)
        simp [M,rowMatrix1140,w,hf,hn]
      · simp [M,rowMatrix1140,hf]
    · simp [M,rowMatrix1140]
    · simp [M,rowMatrix1140,w]
  have hTail (k : RowIndex B C) (j : RowCol E A) : M (P k) j=M0 k j := by
    rcases k with b|c|⟨⟩ <;> rcases j with f|f|j <;>
      simp [M,M0,P,rowMatrix1140,w]
    all_goals split <;> simp
  have hN : N (.inl (.inl ())) ()=1 := by
    simp [N,securedYColumn1302,w]
  refine ⟨w,?_⟩
  intro x
  let t := x (.inl (.inl ()))
  let x0 : RowIndex B C→ℂ := fun k => x (P k)-N (P k) ()*t
  obtain ⟨u,hu⟩ := hv x0
  refine ⟨Sum.elim u (fun _=>t),?_⟩
  have hMap : (Matrix.fromCols (rowMatrix1140 inc s i) (securedYColumn1302 e)).map (eval w)=
      Matrix.fromCols M N := by
    ext k j
    cases j <;> rfl
  rw [hMap,Matrix.fromCols_mulVec]
  change M.mulVec u+N.mulVec (fun _=>t)=x
  have hHead' : M.mulVec u (.inl (.inl ()))=0 := by
    simp [Matrix.mulVec,dotProduct,hHead]
  have hTail' (k : RowIndex B C) : M.mulVec u (P k)=x0 k := by
    have h := congrFun hu k
    simpa only [Matrix.mulVec,dotProduct,hTail,M0] using h
  have hN' (k : RowIndex (Unit⊕B) C) : N.mulVec (fun _=>t) k=N k ()*t := by
    simp [Matrix.mulVec,dotProduct]
  funext k
  rcases k with (⟨⟩|b)|c|⟨⟩
  · simp [hHead',hN',hN,t]
  · change M.mulVec u (P (.inl b))+N.mulVec (fun _=>t) (P (.inl b))=x (P (.inl b))
    rw [hTail',hN']; simp [x0]
  · change M.mulVec u (P (.inr (.inl c)))+N.mulVec (fun _=>t) (P (.inr (.inl c)))=x (P (.inr (.inl c)))
    rw [hTail',hN']; simp [x0]
  · change M.mulVec u (P (.inr (.inr ())))+N.mulVec (fun _=>t) (P (.inr (.inr ())))=x (P (.inr (.inr ())))
    rw [hTail',hN']; simp [x0]

#print axioms low_secured_y_rank1302
end RectangularH3.WidthStep
