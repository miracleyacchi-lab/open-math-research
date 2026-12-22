import HigherFixedGaugeRetainedPullback1600
import HigherActualAnchoredFibre1159Relink1300

namespace RectangularH3.LowDeficit
open MvPolynomial Matrix

/-- The affine core chart uses the two *original* private blocks L,R.
No parameter changes the common fixed quotient on which L and R vanish. -/
noncomputable def higherActualSamePPolynomial1624
    {H V J : Type*} [Fintype J] {E : ℕ}
    (root : H → Matrix (Fin E) J ℂ) (L R : Matrix (Fin E) J ℂ)
    (left right : H → V) (i : H) :
    Matrix (Fin E) J (MvPolynomial (V × J × J) ℂ) :=
  fun e j => C (root i e j) + (∑ t, C (L e t) * X (left i,t,j)) +
    ∑ t, C (R e t) * X (right i,t,j)

theorem higher_actual_same_p_polynomial_eval1624
    {H V J : Type*} [Fintype J] {E : ℕ}
    (root : H → Matrix (Fin E) J ℂ) (L R : Matrix (Fin E) J ℂ)
    (left right : H → V) (c : V × J × J → ℂ) (i : H) :
    (higherActualSamePPolynomial1624 root L R left right i).map (eval c) =
      root i + L * (of fun t j => c (left i,t,j)) + R * (of fun t j => c (right i,t,j)) := by
  ext e j
  simp [higherActualSamePPolynomial1624, Matrix.mul_apply]

/-- Consume the retained nonzero test on the actual two-owner affine
family. An anchor row is unchanged, all specified append edges are
simple, and the remaining polynomial is on the literal scalar atoms. -/
theorem higher_actual_anchored_original_test1624
    {H I V G J : Type} [Fintype J] [DecidableEq J] [Fintype G] {E : ℕ}
    (root : H → Matrix (Fin E) J ℂ) (L R : Matrix (Fin E) J ℂ)
    (left right : H → V) (src dst : G → V) (diff : ∀ g, dst g ≠ src g)
    (anchor : V) (offset : V → Matrix J J ℂ)
    (T : HigherCellAtom H I J E → ℂ)
    (Q : MvPolynomial (HigherCellAtom H I J E) ℂ) (hQ : eval T Q ≠ 0)
    (c₀ : V × J × J → ℂ) (h₀ : ∀ t j, c₀ (anchor,t,j) = 0)
    (hT : ∀ i, Function.Injective
      (of fun e j => T (.inl (i,j),e) : Matrix (Fin E) J ℂ).mulVec)
    (hAnchorInj : ∀ i, Function.Injective
      (root i + L * (of fun t j => c₀ (left i,t,j)) +
        R * (of fun t j => c₀ (right i,t,j))).mulVec)
    (hAnchorRange : ∀ i, LinearMap.range
      (root i + L * (of fun t j => c₀ (left i,t,j)) +
        R * (of fun t j => c₀ (right i,t,j))).mulVecLin =
        LinearMap.range (of fun e j => T (.inl (i,j),e) : Matrix (Fin E) J ℂ).mulVecLin) :
    ∃ (c : V × J × J → ℂ) (F : MvPolynomial (HigherScalarCell1600 H I E) ℂ)
      (g : H → (J → ℂ) ≃ₗ[ℂ] (J → ℂ)),
      (∀ t j, c (anchor,t,j) = 0) ∧
      (∀ q, (((higherEdgeAffineTable src dst offset q).map (eval c)).charpoly).Separable) ∧
      F ≠ 0 ∧
      ∀ s, eval s F = eval (fun (q,e) => match q with
        | .inl (i,j) => ∑ t, (root i + L * (of fun u v => c (left i,u,v)) +
            R * (of fun u v => c (right i,u,v))) e t * g i (Pi.single j 1) t
        | .inr k => s (k,e)) Q := by
  let P := higherActualSamePPolynomial1624 root L R left right
  have ha (i : H) : (P i).map (eval c₀) =
      root i + L * (of fun t j => c₀ (left i,t,j)) + R * (of fun t j => c₀ (right i,t,j)) :=
    higher_actual_same_p_polynomial_eval1624 root L R left right c₀ i
  obtain ⟨g,F,s₀,hF,hEval,_⟩ := higher_fixed_gauge_retained_pullback1600 T Q hQ P c₀
    (fun i => by rw [ha i]; exact hAnchorInj i) hT (fun i => by rw [ha i]; exact hAnchorRange i)
  obtain ⟨c,hc,hSimple,hFib⟩ := higher_actual_anchored_fibre1159
    src dst diff anchor offset F c₀ s₀ h₀ hF
  refine ⟨c,bind₁ (Sum.elim (fun i => C (c i)) X) F,g,hc,hSimple,hFib,?_⟩
  intro s
  rw [higher_t0_whole_record_specialize,hEval]
  apply congrArg (fun f => eval f Q)
  funext a
  rcases a with ⟨q,e⟩
  rcases q with ⟨i,j⟩ | k
  · have he := higher_actual_same_p_polynomial_eval1624 root L R left right c i
    apply Finset.sum_congr rfl
    intro t _
    exact congrArg (fun M : Matrix (Fin E) J ℂ => M e t * g i (Pi.single j 1) t) he
  · rfl

#print axioms higher_actual_same_p_polynomial_eval1624
#print axioms higher_actual_anchored_original_test1624
end RectangularH3.LowDeficit
