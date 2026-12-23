import WidthLowSecured1302
import WidthCommonOpen1140
namespace RectangularH3.WidthStep
open Matrix MvPolynomial
open scoped BigOperators

/-- On precisely the same original raw, all high rows are full rank;
all low rows are full rank after their genuine secured Y-column is
added. This uses the real §5.7 local witnesses and not disjoint
coordinate spaces for different owners. -/
theorem common_exception_rows1338 {E A B C : Type*}
    [Fintype E] [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq E] [DecidableEq A]
    (inc : A→E→Prop) [DecidableRel inc]
    (s : A→ℂ) (hs : Function.Injective s)
    (low : A→Prop) [DecidablePred low]
    (sec : {i // low i}→E)
    (hNot : ∀ i : {i // low i},¬inc i.val (sec i))
    (hHigh : ∀ i,¬low i →
      Fintype.card (Unit⊕B)-Fintype.card {e // inc i e}+
      (Fintype.card C-Fintype.card {e // inc i e})+1≤Fintype.card A-1)
    (hLow : ∀ i,low i →
      Fintype.card B-Fintype.card {e // inc i e}+
      (Fintype.card C-Fintype.card {e // inc i e})+1≤Fintype.card A-1) :
    ∃ v : WidthRaw E A (Unit⊕B) C→ℂ,
      (∀ i,¬low i→Function.Surjective ((rowMatrix1140 inc s i).map (eval v)).mulVec) ∧
      (∀ i : {i // low i},Function.Surjective
        ((Matrix.fromCols (rowMatrix1140 inc s i.val) (securedYColumn1302 (sec i))).map
          (eval v)).mulVec) := by
  classical
  let I := {i // ¬low i} ⊕ {i // low i}
  let J : I→Type _ := fun t=>match t with
    | .inl _=>RowCol E A
    | .inr _=>RowCol E A⊕Unit
  let (i : I) : Fintype (J i) := by cases i <;> dsimp[J] <;> infer_instance
  let M (t : I) : Matrix (RowIndex (Unit⊕B) C) (J t)
      (MvPolynomial (WidthRaw E A (Unit⊕B) C) ℂ) := match t with
    | .inl i=>rowMatrix1140 inc s i.val
    | .inr i=>Matrix.fromCols (rowMatrix1140 inc s i.val) (securedYColumn1302 (sec i))
  have hM (t : I) : ∃ v, Function.Surjective ((M t).map (eval v)).mulVec := by
    cases t with
    | inl i=> exact row_surj_of_card1140 hs i.val (hHigh i.val i.property)
    | inr i=> exact low_secured_y_rank1302 inc s hs i.val (sec i) (hNot i) (hLow i.val i.property)
  obtain ⟨v,hv⟩ := common_surjective1140 M hM
  exact ⟨v,fun i h=>hv (.inl ⟨i,h⟩),fun i=>hv (.inr i)⟩

#print axioms common_exception_rows1338
end RectangularH3.WidthStep
