import WidthFirstOrder1302
import WidthTangentLift1140
namespace RectangularH3.WidthStep
open Matrix MvPolynomial

/-- The old first-factor coordinates only are changed. Both old arms and
all new centres retain exactly their original labels and values. -/
def shiftRaw1302 {E A B C : Type*} (v : FullRaw E A B C→ℂ)
    (d : E→A→ℂ) (t : ℂ) : FullRaw E A B C→ℂ
  | .inl (e,i) => v (.inl (e,i))+t*d e i
  | .inr u => v (.inr u)

theorem eval_shift_y1302 {E A B C : Type*} (s : A→ℂ)
    (v : FullRaw E A B C→ℂ) (d : E→A→ℂ) (t : ℂ) (e : E⊕A) (j : Plus B) :
    eval (shiftRaw1302 v d t) (rawY1140 s e j) = eval v (rawY1140 s e j) := by
  cases e <;> cases j <;> simp [rawY1140,shiftRaw1302]
  split <;> simp

theorem eval_shift_z1302 {E A B C : Type*} (s : A→ℂ)
    (v : FullRaw E A B C→ℂ) (d : E→A→ℂ) (t : ℂ) (e : E⊕A) (j : Plus C) :
    eval (shiftRaw1302 v d t) (rawZ1140 s e j) = eval v (rawZ1140 s e j) := by
  cases e <;> cases j <;> simp [rawZ1140,shiftRaw1302]
  split <;> simp

theorem eval_shift_x1302 {E A B C : Type*} [DecidableEq A]
    (v : FullRaw E A B C→ℂ) (d : E→A→ℂ) (t : ℂ) (e : E⊕A) (i : A) :
    eval (shiftRaw1302 v d t) (rawX1140 e i) =
      eval v (rawX1140 e i) + t*(eval (shiftRaw1302 v d 1) (rawX1140 e i)-eval v (rawX1140 e i)) := by
  cases e with
  | inl e =>
    simp [rawX1140,shiftRaw1302]
  | inr j =>
    by_cases hij : j=i <;> simp [rawX1140,hij]

/-- Exact affine interpolation of the literal full tangent, hence also
of its physical quotient. The perturbation coefficient is computed as
the difference of two evaluations, not posited as an independent map. -/
theorem full_shift_affine1302 {E A B C : Type*}
    [DecidableEq A] [DecidableEq B] [DecidableEq C] (s : A→ℂ)
    (v : FullRaw E A B C→ℂ) (d : E→A→ℂ) (t : ℂ) :
    (fullTangent1140 s).map (eval (shiftRaw1302 v d t)) =
      (fullTangent1140 s).map (eval v) +
        t • ((fullTangent1140 s).map (eval (shiftRaw1302 v d 1)) -
          (fullTangent1140 s).map (eval v)) := by
  simp only [fullTangent1140,tangent_map1140]
  ext ⟨i,j,k⟩ ⟨e,p⟩
  rcases p with p|p|p
  · simp only [tangent1140,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
      eval_shift_y1302,eval_shift_z1302,sub_self,smul_zero,add_zero]
  · simp only [tangent1140,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
      eval_shift_z1302,smul_eq_mul]
    rw [eval_shift_x1302 v d t e i]
    split <;> ring
  · simp only [tangent1140,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
      eval_shift_y1302,smul_eq_mul]
    rw [eval_shift_x1302 v d t e i]
    split <;> ring

noncomputable def quotientAt1302 {E A B C : Type*}
    [DecidableEq A] [DecidableEq B] [DecidableEq C] (s : A→ℂ)
    (v : FullRaw E A B C→ℂ) : Matrix (NewTen A B C) (AllArms E A B C) ℂ :=
  (quotientTangent1140 s).map (eval v)

theorem quotient_shift_affine1302 {E A B C : Type*}
    [DecidableEq A] [DecidableEq B] [DecidableEq C] (s : A→ℂ)
    (v : FullRaw E A B C→ℂ) (d : E→A→ℂ) (t : ℂ) :
    quotientAt1302 s (shiftRaw1302 v d t) =
      quotientAt1302 s v+t•(quotientAt1302 s (shiftRaw1302 v d 1)-quotientAt1302 s v) := by
  ext i j
  have h := congrArg (fun M=>M (newTenEmbed1140 i) j) (full_shift_affine1302 s v d t)
  exact h

/-- First-order kernel columns for the original secured-edge direction
feed the accepted physical quotient exit. The old S configuration is
combined only afterwards in the original common raw. -/
theorem grid_step_of_firstorder1302 {a b c r : ℕ} {K H : Type} [Fintype K] [Fintype H]
    (old : GridSpan a b c r) (s : Fin a→ℂ)
    (v : FullRaw (Fin r) (Fin a) (Fin b) (Fin c)→ℂ) (d : Fin r→Fin a→ℂ)
    (U : Matrix (AllArms (Fin r) (Fin a) (Fin b) (Fin c)) K ℂ)
    (V : Matrix (AllArms (Fin r) (Fin a) (Fin b) (Fin c)) H ℂ)
    (hK : quotientAt1302 s v * V=0)
    (hR : Function.Surjective
      (Matrix.fromCols (quotientAt1302 s v * U)
        ((quotientAt1302 s (shiftRaw1302 v d 1)-quotientAt1302 s v)*V)).mulVec) :
    GridSpan a (b+2) (c+2) (r+a) := by
  obtain ⟨t,_,ht⟩ := first_order_surjective1302 _ _ U V hK hR
  apply grid_step_of_quotient1140 old s
  refine ⟨shiftRaw1302 v d t,?_⟩
  change Function.Surjective (quotientAt1302 s (shiftRaw1302 v d t)).mulVec
  rwa [quotient_shift_affine1302]

#print axioms eval_shift_y1302
#print axioms eval_shift_z1302
#print axioms eval_shift_x1302
#print axioms full_shift_affine1302
#print axioms quotient_shift_affine1302
#print axioms grid_step_of_firstorder1302
end RectangularH3.WidthStep
