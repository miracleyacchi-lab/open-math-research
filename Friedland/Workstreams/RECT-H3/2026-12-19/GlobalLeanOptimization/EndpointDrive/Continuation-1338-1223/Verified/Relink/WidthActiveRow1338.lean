import WidthOldYRank1302
namespace RectangularH3.WidthStep
open Matrix MvPolynomial
open scoped BigOperators

abbrev ActiveRowCol1338 {E A : Type*} (inc : A→E→Prop) (i : A) :=
  {e // inc i e} ⊕ ({e // inc i e} ⊕ {j // j≠i})

def activeRowEmbed1338 {E A : Type*} {inc : A→E→Prop} {i : A} :
    ActiveRowCol1338 inc i→RowCol E A
  | .inl e=>.inl e.val
  | .inr (.inl e)=>.inr (.inl e.val)
  | .inr (.inr j)=>.inr (.inr j.val)

noncomputable def activeRowMatrix1338 {E A B C : Type*}
    (inc : A→E→Prop) [DecidableRel inc] (s : A→ℂ) (i : A) :
    Matrix (RowIndex B C) (ActiveRowCol1338 inc i) (MvPolynomial (WidthRaw E A B C) ℂ) :=
  (rowMatrix1140 inc s i).submatrix id activeRowEmbed1338

/-- The inactive old-edge and own-centre columns are literal zeros.
Hence removing them is an exact restriction, including the physical
old-edge labels. -/
theorem active_row_surj1338 {E A B C : Type*}
    [Fintype E] [Fintype A] [Fintype B] [Fintype C] [DecidableEq A]
    (inc : A→E→Prop) [DecidableRel inc] (s : A→ℂ) (i : A)
    (v : WidthRaw E A B C→ℂ)
    (h : Function.Surjective ((rowMatrix1140 inc s i).map (eval v)).mulVec) :
    Function.Surjective ((activeRowMatrix1338 inc s i).map (eval v)).mulVec := by
  classical
  intro x
  obtain ⟨u,hu⟩ := h x
  refine ⟨u ∘ activeRowEmbed1338,?_⟩
  funext a
  have hh := congrFun hu a
  change (∑ j : ActiveRowCol1338 inc i,
    eval v (rowMatrix1140 inc s i a (activeRowEmbed1338 j))*u (activeRowEmbed1338 j))=x a
  change (∑ j : RowCol E A,eval v (rowMatrix1140 inc s i a j)*u j)=x a at hh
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

#print axioms active_row_surj1338
end RectangularH3.WidthStep
