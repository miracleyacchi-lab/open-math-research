import WidthSecBlock1405
import WidthLowSecured1302
import WidthOmegaVariation1302
namespace RectangularH3.WidthStep
open Matrix MvPolynomial
open scoped BigOperators

variable {E A B C : Type*} [Fintype E] [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq E] [DecidableEq A]

def securedYVec1405 (v : WidthRaw E A B C→ℂ) (sec : E) : RowIndex B C→ℂ :=
  Sum.elim (fun b=>v (.inl (sec,b))) (fun _=>0)

def securedZVec1405 (v : WidthRaw E A B C→ℂ) (sec : E) : RowIndex B C→ℂ :=
  Sum.elim (fun _=>0) (Sum.elim (fun c=>v (.inr (.inl (sec,c)))) (fun _=>0))

omit [Fintype E] [Fintype A] [Fintype B] [Fintype C] [DecidableEq E] [DecidableEq A] in
theorem securedYColumn_eval1405 (v : WidthRaw E A B C→ℂ) (sec : E) :
    (securedYColumn1302 sec).map (eval v)=Matrix.of (fun j (_:Unit)=>securedYVec1405 v sec j) := by
  ext j k
  rcases j with b|c|j <;> simp [securedYColumn1302,securedYVec1405]

omit [Fintype B] [Fintype C] in
/-- The actual derivative on the low reduced row consists of just
the high secured old-Y and old-Z coefficients, with the original
slope gap ratio. No other edge label contributes. -/
theorem sec_derivative_mulVec1405 (f g : E→A) (s : A→ℂ)
    (i l : A) (sec : E) (he : edgeInc1405 f g i sec)
    (v : WidthRaw E A B C→ℂ)
    (z : ActiveRowCol1338 (edgeInc1405 f g) i→ℂ) :
    let e : {e // edgeInc1405 f g i e}:=⟨sec,he⟩
    let ratio:=(s (otherEnd1405 f g i sec)-s l)/(s (otherEnd1405 f g i sec)-s i)
    ((secDerivative1405 f g s i l sec).map (eval v)).mulVec z=
      (ratio*z (.inl e))•securedYVec1405 v sec+
      (ratio*z (.inr (.inl e)))•securedZVec1405 v sec := by
  classical
  let e : {e // edgeInc1405 f g i e}:=⟨sec,he⟩
  let r:ℂ:=(s (otherEnd1405 f g i sec)-s l)/(s (otherEnd1405 f g i sec)-s i)
  change ((secDerivative1405 f g s i l sec).map (eval v)).mulVec z=
    (r*z (.inl e))•securedYVec1405 v sec+(r*z (.inr (.inl e)))•securedZVec1405 v sec
  funext j
  rcases j with b|c|⟨⟩
  · simp only [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,secDerivative1405,
        Matrix.map_apply,apply_ite,map_zero,map_mul,eval_C,eval_X,
        zero_mul,Finset.sum_const_zero,add_zero,Pi.add_apply,Pi.smul_apply,
        securedYVec1405,securedZVec1405,Sum.elim_inl,smul_eq_mul,mul_zero]
    rw [Finset.sum_eq_single e]
    · simp [e,r]
      all_goals ring
    · intro j _ hj
      have hne : j.val≠sec := fun h=>hj (Subtype.ext h)
      simp [hne]
    · simp
  · simp only [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,secDerivative1405,
        Matrix.map_apply,apply_ite,map_zero,map_mul,eval_C,eval_X,
        zero_mul,Finset.sum_const_zero,zero_add,add_zero,Pi.add_apply,Pi.smul_apply,
        securedYVec1405,securedZVec1405,Sum.elim_inr,Sum.elim_inl,smul_eq_mul,mul_zero]
    rw [Finset.sum_eq_single e]
    · simp [e,r]
      all_goals ring
    · intro j _ hj
      have hne : j.val≠sec := fun h=>hj (Subtype.ext h)
      simp [hne]
    · simp
  · simp [Matrix.mulVec,dotProduct,secDerivative1405,
        securedYVec1405,securedZVec1405]

omit [Fintype E] [Fintype A] [Fintype B] [Fintype C] [DecidableEq E] in
theorem securedYVec_vary1405 (v : WidthRaw E A B C→ℂ) (q : A) (ω : B→ℂ) (t : ℂ) (sec : E) :
    securedYVec1405 (varyU1302 v q ω t) sec=securedYVec1405 v sec := by
  funext j
  rcases j with b|c|j <;> rfl

omit [Fintype E] [Fintype A] [Fintype B] [Fintype C] [DecidableEq E] in
theorem securedZVec_vary1405 (v : WidthRaw E A B C→ℂ) (q : A) (ω : B→ℂ) (t : ℂ) (sec : E) :
    securedZVec1405 (varyU1302 v q ω t) sec=securedZVec1405 v sec := by
  funext j
  rcases j with b|c|j <;> rfl

#print axioms securedYColumn_eval1405
#print axioms sec_derivative_mulVec1405
#print axioms securedYVec_vary1405
#print axioms securedZVec_vary1405
end RectangularH3.WidthStep
