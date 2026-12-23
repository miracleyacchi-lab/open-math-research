import WidthOmegaAtRaw1405
namespace RectangularH3.WidthStep
open Matrix MvPolynomial
open scoped BigOperators

/-- The original high incident edge bank, enumerated with the actual
secured edge first. This equivalence is entirely on original labels. -/
def securedBankEquiv1405 {E A : Type*} [DecidableEq E]
    (inc : A→E→Prop) (i : A) (sec : E) (he : inc i sec) :
    Unit⊕{e // inc i e ∧ e≠sec} ≃ {e // inc i e} where
  toFun
    | .inl _=>⟨sec,he⟩
    | .inr e=>⟨e.val,e.property.1⟩
  invFun e:=if h : e.val=sec then .inl () else .inr ⟨e.val,e.property,h⟩
  left_inv x:=by
    rcases x with ⟨⟩|x
    · simp
    · simp [x.property.2]
  right_inv x:=by
    by_cases h : x.val=sec
    · simp only [dif_pos h]
      exact Subtype.ext h.symm
    · simp [h]

/-- The old Y coefficients supplied by omega are transferred to
the actual incident high-bank coordinates without relabelling raw
variables. -/
theorem securedBank_coeff_read1405 {E A B C : Type*} [Fintype E] [Fintype B]
    [DecidableEq E] (inc : A→E→Prop) [DecidableRel inc]
    (i : A) (sec : E) (he : inc i sec)
    (v : WidthRaw E A B C→ℂ)
    (u : Unit⊕{e // inc i e ∧ e≠sec}→ℂ) :
    let F := fun x : {e // inc i e ∧ e≠sec}=>x.val
    let P := securedBankEquiv1405 inc i sec he
    ((oldYPoly1302 (fun e : {e // inc i e}=>e.val)).map (eval v)).mulVec (u ∘ P.symm)=
      ((oldYPoly1302 (Sum.elim (fun _ : Unit=>sec) F)).map (eval v)).mulVec u ∧
      (u ∘ P.symm) ⟨sec,he⟩=u (.inl ()) := by
  classical
  let P:=securedBankEquiv1405 inc i sec he
  constructor
  · funext b
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, oldYPoly1302, eval_X, Function.comp_apply]
    change (∑ e : {e // inc i e},v (.inl (e.val,b))*u (P.symm e))=
      ∑ j : Unit⊕{e // inc i e ∧ e≠sec},
        v (.inl ((Sum.elim (fun _ : Unit=>sec) (fun x : {e // inc i e ∧ e≠sec}=>x.val)) j,b))*u j
    apply Fintype.sum_equiv P.symm
    intro e
    have h : (Sum.elim (fun _ : Unit=>sec) (fun x : {e // inc i e ∧ e≠sec}=>x.val))
        (P.symm e)=e.val := by
      have h1 (x : Unit⊕{e // inc i e ∧ e≠sec}) :
          Sum.elim (fun _ : Unit=>sec) (fun x : {e // inc i e ∧ e≠sec}=>x.val) x=(P x).val := by
        cases x <;> rfl
      rw [h1,P.apply_symm_apply]
    rw [h]
  · change u (P.symm ⟨sec,he⟩)=_
    rw [show P.symm ⟨sec,he⟩=.inl () by
      apply P.injective
      rw [P.apply_symm_apply]
      rfl]

#print axioms securedBankEquiv1405
#print axioms securedBank_coeff_read1405
end RectangularH3.WidthStep
