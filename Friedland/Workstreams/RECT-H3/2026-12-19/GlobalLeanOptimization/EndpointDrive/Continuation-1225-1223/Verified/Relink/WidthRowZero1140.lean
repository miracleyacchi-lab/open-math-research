import WidthRowActual1140
namespace RectangularH3.WidthStep
open scoped BigOperators
open Matrix
variable {A B C E : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype E]

def oldYEval1140 (v : WidthRaw E A B C→ℂ) (e : E) (b : B) : ℂ :=
  v (.inl (e,b))
def oldZEval1140 (v : WidthRaw E A B C→ℂ) (e : E) (c : C) : ℂ :=
  v (.inr (.inl (e,c)))
def newUEval1140 (v : WidthRaw E A B C→ℂ) (j : A) (b : B) : ℂ :=
  v (.inr (.inr (.inl (j,b))))
def newVEval1140 (v : WidthRaw E A B C→ℂ) (j : A) (c : C) : ℂ :=
  v (.inr (.inr (.inr (j,c))))

theorem vecMul_zero_of_surj1140 {I J : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J ℂ) (h : Function.Surjective M.mulVec)
    (w : I→ℂ) (hz : w ᵥ* M=0) : w=0 := by
  classical
  obtain ⟨B,hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp h
  calc
    w = w ᵥ* (M*B) := by rw [hB,Matrix.vecMul_one]
    _ = (w ᵥ* M) ᵥ* B := (Matrix.vecMul_vecMul _ _ _).symm
    _ = 0 := by rw [hz,Matrix.zero_vecMul]

/-- Actual endpoint and foreign equations imply that the residual row
vanishes. Their coefficient matrix is the exact polynomial row matrix
used to select the common raw point. -/
theorem row_zero_of_tests1140
    {inc : A→E→Prop} [DecidableRel inc] (s : A→ℂ) (i : A)
    (v : WidthRaw E A B C→ℂ)
    (hM : Function.Surjective ((rowMatrix1140 inc s i).map (MvPolynomial.eval v)).mulVec)
    (F : B→ℂ) (G : C→ℂ) (k : ℂ)
    (hB : ∀ e,inc i e → ∑ b, oldYEval1140 v e b*F b=0)
    (hC : ∀ e,inc i e → ∑ c, oldZEval1140 v e c*G c=0)
    (hN : ∀ j, (s j-s i)*(∑ b,(newUEval1140 v j b-newUEval1140 v i b)*F b) +
      (s j-s i)*(∑ c,(newVEval1140 v j c-newVEval1140 v i c)*G c) +
      (s j-s i)^2*k=0) : F=0 ∧ G=0 ∧ k=0 := by
  let w : RowIndex B C→ℂ := Sum.elim F (Sum.elim G (fun _=>k))
  let M := (rowMatrix1140 inc s i).map (MvPolynomial.eval v)
  have hz : w ᵥ* M=0 := by
    funext j
    change (∑ q,w q*M q j)=0
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    rcases j with e|e|j
    · by_cases he : inc i e
      · simpa [M,rowMatrix1140,w,he,oldYEval1140,mul_comm] using hB e he
      · simp [M,rowMatrix1140,w,he]
    · by_cases he : inc i e
      · simpa [M,rowMatrix1140,w,he,oldZEval1140,mul_comm] using hC e he
      · simp [M,rowMatrix1140,w,he]
    · simp only [M,Matrix.map_apply,rowMatrix1140,w,Sum.elim_inl,Sum.elim_inr,
        map_mul,map_sub,MvPolynomial.eval_C,MvPolynomial.eval_X,Fintype.sum_unique]
      simp_rw [mul_comm (F _) _,mul_comm (G _) _,mul_assoc,←Finset.mul_sum]
      simpa [newUEval1140,newVEval1140,mul_comm,add_assoc] using hN j
  have hw := vecMul_zero_of_surj1140 M hM w hz
  refine ⟨?_,?_,?_⟩
  · funext b
    exact congrFun hw (.inl b)
  · funext c
    exact congrFun hw (.inr (.inl c))
  · exact congrFun hw (.inr (.inr ()))

#print axioms vecMul_zero_of_surj1140
#print axioms row_zero_of_tests1140
end RectangularH3.WidthStep
