import SharedMiddle

namespace RectangularH3.OneSided
open MvPolynomial
open scoped Matrix BigOperators
noncomputable section
variable {T P : Type*} [Fintype T] [Fintype P]

private theorem pol_rel (e : Coord T ≃ P) (v : SharedVar P → ℂ)
    (j : Option (Coord T)) (p : Coord T) :
    eval (v ∘ markRename e) (polynomialRel j p) =
      sharedRel v (Equiv.optionCongr e j) (e p) := by
  cases j with
  | some i => simp [polynomialRel,polynomialY,markRename,sharedRel,sharedY]
  | none =>
    simp only [polynomialRel, Option.elim_none, map_neg, map_sum, polynomialY, eval_X]
    change -(∑ k, sharedY v (e k) (e p)) = -(∑ k, sharedY v k (e p))
    exact congrArg Neg.neg (e.sum_comp (fun k => sharedY v k (e p)))

theorem mark_eqs (e : Coord T ≃ P) (v : SharedVar P → ℂ)
    (s : Option P → ℂ) (lam f : P → ℂ) (i : T) :
    let A := (markMatrix (s ∘ Equiv.optionCongr e) (lam ∘ e)).map
      (eval (v ∘ markRename e))
    let j₀ := e (0,i)
    A.mulVec (f ∘ e) (0,i) = sharedDot (sharedY v j₀) f ∧
    A.mulVec (f ∘ e) (1,i) = sharedDot (fun p => lam p * sharedY v j₀ p) f ∧
    A.mulVec (f ∘ e) (2,i) =
      ∑ j, (sharedV v j - sharedV v (some j₀)) / (s j - s (some j₀)) *
        sharedDot (sharedRel v j) f := by
  dsimp only
  classical
  constructor
  · simp only [markMatrix,Matrix.mulVec,dotProduct,Matrix.map_apply,Matrix.of_apply,
      ite_true,polynomialY,eval_X,sharedDot]
    change (∑ p, sharedY v (e (0,i)) (e p) * f (e p)) = _
    exact e.sum_comp (fun p => sharedY v (e (0,i)) p * f p)
  constructor
  · simp only [markMatrix,Matrix.mulVec,dotProduct,Matrix.map_apply,Matrix.of_apply,
      show (1 : Fin 3) ≠ 0 by decide, if_false, ite_true, polynomialY,
      map_mul, eval_C, eval_X, sharedDot]
    change (∑ p, lam (e p) * sharedY v (e (0,i)) (e p) * f (e p)) = _
    exact e.sum_comp (fun p => lam p * sharedY v (e (0,i)) p * f p)
  · simp only [markMatrix,Matrix.mulVec,dotProduct,Matrix.map_apply,Matrix.of_apply,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, if_false,
      map_sum,map_mul,map_sub,eval_C,polynomialV,eval_X,pol_rel]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [div_eq_mul_inv]
    let a (j : Option P) := (sharedV v j - sharedV v (some (e (0,i)))) *
      (s j - s (some (e (0,i))))⁻¹
    let g (j : Option P) (p : P) := sharedRel v j p * f p
    let E := Equiv.optionCongr e
    change (∑ j, ∑ p, a (E j) * sharedRel v (E j) (e p) * f (e p)) = _
    calc
      _ = ∑ j, a (E j) * ∑ p, g (E j) (e p) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun p _ => mul_assoc _ _ _)
      _ = ∑ j, a (E j) * ∑ p, g (E j) p := by
        exact Finset.sum_congr rfl (fun j _ =>
          congrArg (fun x => a (E j) * x) (e.sum_comp (g (E j))))
      _ = _ := E.sum_comp (fun j => a j * ∑ p, g j p)


#print axioms mark_eqs
end
end RectangularH3.OneSided
