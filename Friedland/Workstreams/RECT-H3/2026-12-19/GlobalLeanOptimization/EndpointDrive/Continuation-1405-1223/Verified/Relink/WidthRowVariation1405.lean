import WidthActiveRow1338
import WidthOmegaVariation1302
namespace RectangularH3.WidthStep
open Matrix MvPolynomial
open scoped BigOperators

variable {E A B C : Type*}
  [Fintype E] [Fintype A] [DecidableEq A]

/-- Lift a vector on the original incident old Y-bank into the active
row columns, leaving old Z and foreign coordinates unchanged. -/
def liftYBank1405 {inc : A→E→Prop} {i : A} (u : {e // inc i e}→ℂ) :
    ActiveRowCol1338 inc i→ℂ :=
  Sum.elim u (fun _=>0)

/-- The original incidence-restricted matrix maps old Y corrections
to precisely the B strip. -/
theorem active_y_bank_read1405 (inc : A→E→Prop) [DecidableRel inc]
    (s : A→ℂ) (i : A) (v : WidthRaw E A B C→ℂ) (u : {e // inc i e}→ℂ) :
    ((activeRowMatrix1338 inc s i).map (eval v)).mulVec (liftYBank1405 u)=
      Sum.elim (((oldYPoly1302 (fun e : {e // inc i e}=>e.val)).map (eval v)).mulVec u)
        (fun _=>0) := by
  classical
  funext j
  rcases j with j|j|j
  · simp [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,activeRowMatrix1338,
        activeRowEmbed1338,liftYBank1405,rowMatrix1140,oldYPoly1302,Subtype.property]
  · simp [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,activeRowMatrix1338,
        activeRowEmbed1338,liftYBank1405,rowMatrix1140]
  · simp [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,activeRowMatrix1338,
        activeRowEmbed1338,liftYBank1405,rowMatrix1140]

/-- Scalar multiplying ω in a row when the original new centre q is
varied. q=i is allowed for the low row and uses the subtraction
already present in the original foreign difference columns. -/
noncomputable def variationWeight1405 {inc : A→E→Prop} (s : A→ℂ) (i q : A)
    (u : ActiveRowCol1338 inc i→ℂ) : ℂ :=
  ∑ j : {j : A // j≠i}, (s j.val-s i)*
    ((if j.val=q then (1:ℂ) else 0)-(if i=q then 1 else 0))*
    u (.inr (.inr j))

omit [Fintype E] in
theorem high_variation_weight1405 {inc : A→E→Prop} (s : A→ℂ) (i : A)
    (q : {j : A // j≠i}) (u : ActiveRowCol1338 inc i→ℂ) :
    variationWeight1405 s i q.val u=(s q.val-s i)*u (.inr (.inr q)) := by
  classical
  unfold variationWeight1405
  rw [Finset.sum_eq_single q]
  · simp [q.property.symm]
  · intro j _ hj
    have hj' : j.val≠q.val := fun h=>hj (Subtype.ext h)
    simp [hj',q.property.symm]
  · simp

/-- All rows use the same actual raw variation. Its exact change on
a fixed row is a multiple of ω in the B strip and is zero on the
other strip and corner. -/
theorem active_row_vary1405 (inc : A→E→Prop) [DecidableRel inc]
    (s : A→ℂ) (i q : A) (v : WidthRaw E A B C→ℂ) (ω : B→ℂ) (t : ℂ)
    (u : ActiveRowCol1338 inc i→ℂ) :
    ((activeRowMatrix1338 inc s i).map (eval (varyU1302 v q ω t))).mulVec u=
      ((activeRowMatrix1338 inc s i).map (eval v)).mulVec u+
        (t*variationWeight1405 s i q u)•(Sum.elim ω (fun _=>0)) := by
  classical
  funext a
  rcases a with b|c|⟨⟩
  · simp only [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,activeRowMatrix1338,
      Matrix.map_apply,Matrix.submatrix_apply,id_eq,activeRowEmbed1338,rowMatrix1140,
      map_mul,map_sub,Subtype.property,if_true,eval_X,eval_C,varyU1302,Pi.add_apply,Pi.smul_apply,
      Sum.elim_inl,smul_eq_mul,map_zero]
    have h (j : {j:A // j≠i}) :
        (s j.val-s i)*
          ((v (.inr (.inr (.inl (j.val,b))))+
            (if j.val=q then t*ω b else 0)) -
           (v (.inr (.inr (.inl (i,b))))+(if i=q then t*ω b else 0)))*
          u (.inr (.inr j)) =
        (s j.val-s i)*(v (.inr (.inr (.inl (j.val,b))))-
          v (.inr (.inr (.inl (i,b)))))*u (.inr (.inr j))+
        t*((s j.val-s i)*((if j.val=q then (1:ℂ) else 0)-
          (if i=q then 1 else 0))*u (.inr (.inr j)))*ω b := by
      by_cases h1 : j.val=q <;> by_cases h2 : i=q <;> simp [h1,h2] <;> ring
    simp only [zero_mul,Finset.sum_const_zero,zero_add]
    simp_rw [h,Finset.sum_add_distrib]
    have hs : (∑ j : {j:A // j≠i}, t*((s j.val-s i)*
        ((if j.val=q then (1:ℂ) else 0)-(if i=q then 1 else 0))*u (.inr (.inr j)))*ω b)=
        t*variationWeight1405 s i q u*ω b := by
      unfold variationWeight1405
      rw [Finset.mul_sum,Finset.sum_mul]
    rw [hs]
    ring
  · simp [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,activeRowMatrix1338,
      Matrix.map_apply,Matrix.submatrix_apply,id_eq,activeRowEmbed1338,rowMatrix1140,
      varyU1302,Subtype.property]
  · simp [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,activeRowMatrix1338,
      Matrix.map_apply,Matrix.submatrix_apply,id_eq,activeRowEmbed1338,rowMatrix1140]

/-- The actual old Y bank compensates the varied row. Hence rank is
unchanged and a particular high kernel keeps its foreign weights. -/
theorem active_row_vary_compensate1405 (inc : A→E→Prop) [DecidableRel inc]
    (s : A→ℂ) (i q : A) (v : WidthRaw E A B C→ℂ) (ω : B→ℂ) (t : ℂ)
    (u : ActiveRowCol1338 inc i→ℂ) (b : {e // inc i e}→ℂ)
    (hb : ((oldYPoly1302 (fun e : {e // inc i e}=>e.val)).map (eval v)).mulVec b=ω) :
    let w := varyU1302 v q ω t
    ((activeRowMatrix1338 inc s i).map (eval w)).mulVec
      (u-(t*variationWeight1405 s i q u)•liftYBank1405 b)=
      ((activeRowMatrix1338 inc s i).map (eval v)).mulVec u := by
  let w := varyU1302 v q ω t
  have hb' : ((oldYPoly1302 (fun e : {e // inc i e}=>e.val)).map (eval w)).mulVec b=ω := by
    have hM : (oldYPoly1302 (fun e : {e // inc i e}=>e.val)).map (eval w)=
        (oldYPoly1302 (fun e : {e // inc i e}=>e.val)).map (eval v) :=
      oldY_vary_invariant1302 v q ω t _
    rw [hM,hb]
  change ((activeRowMatrix1338 inc s i).map (eval w)).mulVec _=_
  rw [Matrix.mulVec_sub,Matrix.mulVec_smul,active_y_bank_read1405 inc s i w b,hb',
    active_row_vary1405 inc s i q v ω t u,add_sub_cancel_right]

#print axioms active_y_bank_read1405
#print axioms high_variation_weight1405
#print axioms active_row_vary1405
#print axioms active_row_vary_compensate1405
end RectangularH3.WidthStep
