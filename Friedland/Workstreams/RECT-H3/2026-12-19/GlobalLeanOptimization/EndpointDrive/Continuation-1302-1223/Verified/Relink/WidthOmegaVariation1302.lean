import WidthOmegaActual1302
namespace RectangularH3.WidthStep
open Matrix MvPolynomial
open scoped BigOperators

/-- Only the original new-U coordinates of owner q change. Old edge
labels, all original old-Y/Z, and every new-V coordinate remain fixed. -/
def varyU1302 {E A B C : Type*} [DecidableEq A]
    (v : WidthRaw E A B C→ℂ) (q : A) (ω : B→ℂ) (t : ℂ) :
    WidthRaw E A B C→ℂ
  | .inr (.inr (.inl (j,b))) => v (.inr (.inr (.inl (j,b))))+
      (if j=q then t*ω b else 0)
  | u => v u

noncomputable def foreignB1302 {E A B C : Type*} (inc : A→E→Prop)
    [DecidableRel inc] (s : A→ℂ) (v : WidthRaw E A B C→ℂ) (i : A) :
    Matrix B A ℂ :=
  ((rowMatrix1140 inc s i).map (eval v)).submatrix Sum.inl
    (fun j=>.inr (.inr j))

noncomputable def foreignC1302 {E A B C : Type*} (inc : A→E→Prop)
    [DecidableRel inc] (s : A→ℂ) (v : WidthRaw E A B C→ℂ) (i : A) :
    Matrix C A ℂ :=
  ((rowMatrix1140 inc s i).map (eval v)).submatrix (fun c=>.inr (.inl c))
    (fun j=>.inr (.inr j))

theorem oldY_vary_invariant1302 {E A B C F : Type*} [DecidableEq A]
    (v : WidthRaw E A B C→ℂ) (q : A) (ω : B→ℂ) (t : ℂ) (f : F→E) :
    (oldYPoly1302 f).map (eval (varyU1302 v q ω t)) =
      (oldYPoly1302 f).map (eval v) := by
  ext i j
  simp [oldYPoly1302,Matrix.map_apply,varyU1302]

theorem foreignC_vary_invariant1302 {E A B C : Type*} [DecidableEq A]
    (inc : A→E→Prop) [DecidableRel inc] (s : A→ℂ)
    (v : WidthRaw E A B C→ℂ) (q : A) (ω : B→ℂ) (t : ℂ) (i : A) :
    foreignC1302 inc s (varyU1302 v q ω t) i=foreignC1302 inc s v i := by
  ext c j
  simp [foreignC1302,rowMatrix1140,Matrix.submatrix_apply,Matrix.map_apply,varyU1302]

/-- Exact new-U variation of each physical foreign-B column. No arbitrary
new row map is substituted for the rowMatrix from the original raw. -/
theorem foreignB_vary_entry1302 {E A B C : Type*} [DecidableEq A]
    (inc : A→E→Prop) [DecidableRel inc] (s : A→ℂ)
    (v : WidthRaw E A B C→ℂ) (q : A) (ω : B→ℂ) (t : ℂ) (i j : A) (b : B) :
    foreignB1302 inc s (varyU1302 v q ω t) i b j =
      foreignB1302 inc s v i b j +
        (s j-s i)*((if j=q then (1:ℂ) else 0)-(if i=q then 1 else 0))*t*ω b := by
  by_cases hj : j=q <;> by_cases hi : i=q <;>
    simp [foreignB1302,rowMatrix1140,Matrix.submatrix_apply,Matrix.map_apply,varyU1302,hj,hi] <;> ring

/-- At the high owner i≠q, exactly one foreign column was changed.
Its actual high bank expansion varies along ω by the displayed factor. -/
theorem high_foreignB_vary1302 {E A B C : Type*} [Fintype A] [DecidableEq A]
    (inc : A→E→Prop) [DecidableRel inc] (s : A→ℂ)
    (v : WidthRaw E A B C→ℂ) (q i : A) (hqi : q≠i)
    (ω : B→ℂ) (t : ℂ) (γ : A→ℂ) :
    (foreignB1302 inc s (varyU1302 v q ω t) i).mulVec γ =
      (foreignB1302 inc s v i).mulVec γ+
        (t*(s q-s i)*γ q) • ω := by
  funext b
  simp only [Matrix.mulVec,dotProduct,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    foreignB_vary_entry1302,if_neg (Ne.symm hqi),sub_zero,add_mul,Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single q]
  · simp
    ring
  · intro j _ hj
    simp [hj]
  · simp

/-- The same low conormal, if it kills ω, still evaluates every foreign
B column identically even when q is the low owner itself. -/
theorem low_foreignB_vary1302 {E A B C : Type*} [Fintype B] [DecidableEq A]
    (inc : A→E→Prop) [DecidableRel inc] (s : A→ℂ)
    (v : WidthRaw E A B C→ℂ) (q l j : A)
    (ω L : B→ℂ) (t : ℂ) (hL : ∑ b,L b*ω b=0) :
    (∑ b,L b*foreignB1302 inc s (varyU1302 v q ω t) l b j) =
      ∑ b,L b*foreignB1302 inc s v l b j := by
  simp only [foreignB_vary_entry1302,mul_add,Finset.sum_add_distrib]
  have h : ∑ b,L b*((s j-s l) * ((if j=q then (1:ℂ) else 0)-(if l=q then 1 else 0))*t*ω b) =
      ((s j-s l)*((if j=q then (1:ℂ) else 0)-(if l=q then 1 else 0))*t) *
        (∑ b,L b*ω b) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [h,hL,mul_zero,add_zero]

/-- The high bank's real expansion at the varied parameter. Its secured
edge coefficient increases by t*(s_q-s_i)*gamma_q when u_e=1. -/
theorem high_bank_expansion_vary1302 {E A B C P : Type*}
    [Fintype A] [DecidableEq A] [Fintype P]
    (inc : A→E→Prop) [DecidableRel inc] (s : A→ℂ)
    (v : WidthRaw E A B C→ℂ) (q i : A) (hqi : q≠i)
    (ω : B→ℂ) (t : ℂ) (γ : A→ℂ)
    (e : E) (f : P→E) (c u : Unit⊕P→ℂ)
    (hU : ((oldYPoly1302 (Sum.elim (fun _ : Unit=>e) f)).map (eval v)).mulVec u=ω)
    (hC : ((oldYPoly1302 (Sum.elim (fun _ : Unit=>e) f)).map (eval v)).mulVec c=
      (foreignB1302 inc s v i).mulVec γ)
    (hu : u (.inl ())=1) :
    ((oldYPoly1302 (Sum.elim (fun _ : Unit=>e) f)).map (eval (varyU1302 v q ω t))).mulVec
      (c+(t*(s q-s i)*γ q)•u) =
        (foreignB1302 inc s (varyU1302 v q ω t) i).mulVec γ ∧
      (c+(t*(s q-s i)*γ q)•u) (.inl ()) = c (.inl ())+t*(s q-s i)*γ q := by
  constructor
  · rw [oldY_vary_invariant1302,Matrix.mulVec_add,Matrix.mulVec_smul,hC,hU,
      high_foreignB_vary1302 inc s v q i hqi]
  · simp [hu]

#print axioms oldY_vary_invariant1302
#print axioms foreignC_vary_invariant1302
#print axioms foreignB_vary_entry1302
#print axioms high_foreignB_vary1302
#print axioms low_foreignB_vary1302
#print axioms high_bank_expansion_vary1302
end RectangularH3.WidthStep
