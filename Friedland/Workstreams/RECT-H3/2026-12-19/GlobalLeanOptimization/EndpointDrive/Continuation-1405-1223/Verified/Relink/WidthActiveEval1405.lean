import WidthActiveRow1338
import WidthLowSecured1302
namespace RectangularH3.WidthStep
open Matrix MvPolynomial
open scoped BigOperators
theorem active_row_eval1405 {E A B C : Type*}
    [Fintype E] [Fintype A] [Fintype B] [Fintype C] [DecidableEq A]
    (inc : A→E→Prop) [DecidableRel inc] (s : A→ℂ) (i : A)
    (v : WidthRaw E A B C→ℂ)
    (u : RowCol E A→ℂ) :
    ((activeRowMatrix1338 inc s i).map (eval v)).mulVec
      (u ∘ activeRowEmbed1338) =
      ((rowMatrix1140 inc s i).map (eval v)).mulVec u := by
  classical
  funext a
  let x := ((rowMatrix1140 inc s i).map (eval v)).mulVec u
  have hh : (∑ j : RowCol E A,eval v (rowMatrix1140 inc s i a j)*u j)=x a := rfl
  change (∑ j : ActiveRowCol1338 inc i,
    eval v (rowMatrix1140 inc s i a (activeRowEmbed1338 j))*u (activeRowEmbed1338 j))=x a
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type] at hh ⊢
  have hB (j : E) (hj : ¬inc i j) : rowMatrix1140 inc s i a (.inl j)=0 := by
    rcases a with a|a|a <;> simp [rowMatrix1140,hj]
  have hC (j : E) (hj : ¬inc i j) : rowMatrix1140 inc s i a (.inr (.inl j))=0 := by
    rcases a with a|a|a <;> simp [rowMatrix1140,hj]
  have hN : rowMatrix1140 inc s i a (.inr (.inr i))=0 := by
    rcases a with a|a|a <;> simp [rowMatrix1140]
  rw [←Fintype.sum_subtype_add_sum_subtype (p:=fun e:E=>inc i e),
      ←Fintype.sum_subtype_add_sum_subtype (p:=fun e:E=>inc i e),
      ←Fintype.sum_subtype_add_sum_subtype (p:=fun j:A=>j≠i)] at hh
  simp only [activeRowEmbed1338] 
  -- three complementary sums are zero
  have hB' : (∑ j : {e:E // ¬inc i e}, eval v (rowMatrix1140 inc s i a (.inl j.val))*u (.inl j.val))=0 := by
    apply Finset.sum_eq_zero
    intro j _; rw [hB _ j.property,map_zero,zero_mul]
  have hC' : (∑ j : {e:E // ¬inc i e}, eval v (rowMatrix1140 inc s i a (.inr (.inl j.val)))*u (.inr (.inl j.val)))=0 := by
    apply Finset.sum_eq_zero
    intro j _; rw [hC _ j.property,map_zero,zero_mul]
  have hN' : (∑ j : {j:A // ¬j≠i}, eval v (rowMatrix1140 inc s i a (.inr (.inr j.val)))*u (.inr (.inr j.val)))=0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [not_ne_iff.mp j.property,hN,map_zero,zero_mul]
  simpa only [hB',hC',hN',add_zero] using hh


/-- Removing inactive zero columns commutes with the secured low
augmentation, so the smaller active low row has one fewer column
than its row dimension, without losing the genuine augmentation. -/
theorem active_low_aug_surj1405 {E A B C : Type*}
    [Fintype E] [Fintype A] [Fintype B] [Fintype C] [DecidableEq A]
    (inc : A→E→Prop) [DecidableRel inc] (s : A→ℂ) (i : A) (e : E)
    (v : WidthRaw E A B C→ℂ)
    (h : Function.Surjective ((Matrix.fromCols (rowMatrix1140 inc s i)
      (securedYColumn1302 e)).map (eval v)).mulVec) :
    Function.Surjective ((Matrix.fromCols (activeRowMatrix1338 inc s i)
      (securedYColumn1302 e)).map (eval v)).mulVec := by
  classical
  let M := (rowMatrix1140 inc s i).map (eval v)
  let N := (activeRowMatrix1338 inc s i).map (eval v)
  let Y := (securedYColumn1302 e : Matrix (RowIndex B C) Unit _).map (eval v)
  have hm : (Matrix.fromCols (rowMatrix1140 inc s i)
      (securedYColumn1302 e)).map (eval v)=Matrix.fromCols M Y := by
    ext a j
    rcases j with j|j <;> rfl
  have hn : (Matrix.fromCols (activeRowMatrix1338 inc s i)
      (securedYColumn1302 e)).map (eval v)=Matrix.fromCols N Y := by
    ext a j
    rcases j with j|j <;> rfl
  rw [hm] at h
  rw [hn]
  intro x
  obtain ⟨u,hu⟩ := h x
  rw [Matrix.fromCols_mulVec] at hu
  refine ⟨Sum.elim ((u ∘ Sum.inl) ∘ activeRowEmbed1338) (u ∘ Sum.inr),?_⟩
  rw [Matrix.fromCols_mulVec]
  change N.mulVec ((u ∘ Sum.inl) ∘ activeRowEmbed1338)+Y.mulVec (u ∘ Sum.inr)=x
  rw [active_row_eval1405 inc s i v]
  exact hu

#print axioms active_row_eval1405
#print axioms active_low_aug_surj1405
end RectangularH3.WidthStep
