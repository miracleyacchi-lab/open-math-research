import WidthHighKernel1338
import WidthLowSecured1302
import WidthCommonOpen1140
namespace RectangularH3.WidthStep
open Matrix MvPolynomial
open scoped BigOperators

/-- For one paired high/low, all actual row ranks, old-bank
independences and the two-bank span needed to construct ω are
simultaneously obtained on the original WidthRaw. The high
incident bank is retained even when its secured-first enumeration
is used by the omega map. -/
theorem pair_rank_open1405 {E A B C P Q : Type}
    [Fintype E] [Fintype A] [Fintype B] [Fintype C] [Fintype P] [Fintype Q]
    [DecidableEq E] [DecidableEq A]
    (inc : A→E→Prop) [DecidableRel inc] (s : A→ℂ) (hs : Function.Injective s)
    (i l : A) (e : E) (he : ¬inc l e)
    (f : P→E) (g : Q→E)
    (hF : Function.Injective (Sum.elim (fun _ : Unit=>e) f))
    (hG : Function.Injective (Sum.elim (fun _ : Unit=>e) g))
    (hD : Function.Injective (Sum.elim f g))
    (hHigh : Fintype.card (Unit⊕B)-Fintype.card {e // inc i e}+
      (Fintype.card C-Fintype.card {e // inc i e})+1≤Fintype.card A-1)
    (hLow : Fintype.card B-Fintype.card {e // inc l e}+
      (Fintype.card C-Fintype.card {e // inc l e})+1≤Fintype.card A-1)
    (hY : Fintype.card {e // inc i e}≤Fintype.card (Unit⊕B))
    (hZ : Fintype.card {e // inc i e}≤Fintype.card C)
    (hcF : 1+Fintype.card P≤Fintype.card (Unit⊕B))
    (hcG : 1+Fintype.card Q≤Fintype.card (Unit⊕B))
    (hcD : Fintype.card (Unit⊕B)≤Fintype.card P+Fintype.card Q) :
    ∃ v : WidthRaw E A (Unit⊕B) C→ℂ,
      Function.Surjective ((rowMatrix1140 inc s i).map (eval v)).mulVec ∧
      Function.Surjective ((Matrix.fromCols (rowMatrix1140 inc s l)
        (securedYColumn1302 e)).map (eval v)).mulVec ∧
      Function.Injective ((oldYPoly1302 (fun e : {e // inc i e}=>e.val)).map (eval v)).mulVec ∧
      Function.Injective ((oldZPoly1338 (fun e : {e // inc i e}=>e.val)).map (eval v)).mulVec ∧
      Function.Injective ((oldYPoly1302 (Sum.elim (fun _ : Unit=>e) f)).map (eval v)).mulVec ∧
      Function.Injective ((oldYPoly1302 (Sum.elim (fun _ : Unit=>e) g)).map (eval v)).mulVec ∧
      Function.Surjective ((oldYPoly1302 (Sum.elim f g)).map (eval v)).mulVec := by
  classical
  let V := WidthRaw E A (Unit⊕B) C
  let Test := Unit ⊕ (Unit ⊕ (Unit ⊕ (Unit ⊕ (Unit ⊕ (Unit ⊕ Unit)))))
  let I : Test→Type := fun t=>match t with
    | .inl _=>RowIndex (Unit⊕B) C
    | .inr (.inl _)=>RowIndex (Unit⊕B) C
    | .inr (.inr (.inl _))=>{x:E // inc i x}
    | .inr (.inr (.inr (.inl _)))=>{x:E // inc i x}
    | .inr (.inr (.inr (.inr (.inl _))))=>Unit⊕P
    | .inr (.inr (.inr (.inr (.inr (.inl _)))))=>Unit⊕Q
    | .inr (.inr (.inr (.inr (.inr (.inr _)))))=>Unit⊕B
  let J : Test→Type := fun t=>match t with
    | .inl _=>RowCol E A
    | .inr (.inl _)=>RowCol E A⊕Unit
    | .inr (.inr (.inl _))=>Unit⊕B
    | .inr (.inr (.inr (.inl _)))=>C
    | .inr (.inr (.inr (.inr (.inl _))))=>Unit⊕B
    | .inr (.inr (.inr (.inr (.inr (.inl _)))))=>Unit⊕B
    | .inr (.inr (.inr (.inr (.inr (.inr _)))))=>P⊕Q
  let (t : Test) : Fintype (I t) := by
    rcases t with x|x|x|x|x|x|x <;> dsimp[I] <;> infer_instance
  let (t : Test) : Fintype (J t) := by
    rcases t with x|x|x|x|x|x|x <;> dsimp[J] <;> infer_instance
  let M (t : Test) : Matrix (I t) (J t) (MvPolynomial V ℂ) := match t with
    | .inl _=>rowMatrix1140 inc s i
    | .inr (.inl _)=>Matrix.fromCols (rowMatrix1140 inc s l) (securedYColumn1302 e)
    | .inr (.inr (.inl _))=>(oldYPoly1302 (fun x : {e // inc i e}=>x.val))ᵀ
    | .inr (.inr (.inr (.inl _)))=>(oldZPoly1338 (fun x : {e // inc i e}=>x.val))ᵀ
    | .inr (.inr (.inr (.inr (.inl _))))=>(oldYPoly1302 (Sum.elim (fun _ : Unit=>e) f))ᵀ
    | .inr (.inr (.inr (.inr (.inr (.inl _)))))=>(oldYPoly1302 (Sum.elim (fun _ : Unit=>e) g))ᵀ
    | .inr (.inr (.inr (.inr (.inr (.inr _)))))=>oldYPoly1302 (Sum.elim f g)
  have hOpen (t : Test) : ∃ v : V→ℂ,Function.Surjective ((M t).map (eval v)).mulVec := by
    rcases t with t|t|t|t|t|t|t
    · exact row_surj_of_card1140 hs i hHigh
    · exact low_secured_y_rank1302 inc s hs l e he hLow
    · obtain ⟨v,hv⟩:=old_Y_independent_witness1302 (A:=A) (C:=C)
          (fun x : {e // inc i e}=>x.val) Subtype.val_injective hY
      exact ⟨v,hv⟩
    · obtain ⟨v,hv⟩:=old_Z_independent_witness1338 (A:=A) (B:=Unit⊕B)
          (fun x : {e // inc i e}=>x.val) Subtype.val_injective hZ
      exact ⟨v,hv⟩
    · have hc : Fintype.card (Unit⊕P)≤Fintype.card (Unit⊕B) := by simpa only [Fintype.card_sum,Fintype.card_unit] using hcF
      obtain ⟨v,hv⟩:=old_Y_independent_witness1302 (A:=A) (C:=C) _ hF hc
      exact ⟨v,hv⟩
    · have hc : Fintype.card (Unit⊕Q)≤Fintype.card (Unit⊕B) := by simpa only [Fintype.card_sum,Fintype.card_unit] using hcG
      obtain ⟨v,hv⟩:=old_Y_independent_witness1302 (A:=A) (C:=C) _ hG hc
      exact ⟨v,hv⟩
    · have hc : Fintype.card (Unit⊕B)≤Fintype.card (P⊕Q) := by simpa only [Fintype.card_sum] using hcD
      exact old_Y_span_witness1302 (A:=A) (C:=C) _ hD hc
  obtain ⟨v,hv⟩:=common_surjective1140 M hOpen
  refine ⟨v,hv (.inl ()),hv (.inr (.inl ())),?_,?_,?_,?_,hv (.inr (.inr (.inr (.inr (.inr (.inr ()))))))⟩
  · apply inj_of_transpose_surjective1302
    exact hv (.inr (.inr (.inl ())))
  · apply inj_of_transpose_surjective1302
    exact hv (.inr (.inr (.inr (.inl ()))))
  · apply inj_of_transpose_surjective1302
    exact hv (.inr (.inr (.inr (.inr (.inl ())))))
  · apply inj_of_transpose_surjective1302
    exact hv (.inr (.inr (.inr (.inr (.inr (.inl ()))))))

#print axioms pair_rank_open1405
end RectangularH3.WidthStep
