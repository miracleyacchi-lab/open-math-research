import SharedSpineActualPairAndRadialDimension
import Mathlib.RingTheory.MvPolynomial.Basic

namespace RectangularH3.SharedSpine.Literal
open Matrix Module MvPolynomial

/-- A single fixed-P pair pivot supplies the projected tangent dimension
at all labels on the original raw chart. Separate witnesses are used
only to show that the finite product is nonzero. -/
theorem actual_all_pair_dimensions_guard
    {Z : Type} {a b r : ℕ}
    (vars : ((Fin r × Fin a) ⊕ (Fin r × Fin b)) ↪ Z)
    (s : Fin r) (pa : Fin a) (pb : Fin b)
    (x₀ : Fin r → Fin a → ℂ) (y₀ : Fin r → Fin b → ℂ)
    (pr : Fin (r+(a-1)+(b-1)) → MarkPairArm a b r)
    (pc : Fin (r+(a-1)+(b-1)) → Fin a × Fin b)
    (hP : ((rawPairNormalConstraint x₀ y₀ s).submatrix pr pc).det ≠ 0) :
    let X v (i : Fin r) (u : Fin a) := v (vars (.inl (i,u)))
    let Y v (i : Fin r) (u : Fin b) := v (vars (.inr (i,u)))
    ∃ G : MvPolynomial Z ℂ, G ≠ 0 ∧ ∀ v : Z → ℂ, eval v G ≠ 0 →
      (∀ i, X v i pa ≠ 0 ∧ Y v i pb ≠ 0) ∧
      finrank ℂ (radialSpan (X v) (Y v)) = r ∧
      ∀ i, finrank ℂ (LinearMap.range
        ((((radialSpan (X v) (Y v)).mkQ).comp (pairDLinear (X v i) (Y v i))).comp
          (rawPairZeroChart pa pb).subtype)) = (a-1)+(b-1) := by
  classical
  dsimp only
  let Xp (i : Fin r) (j : Fin a) : MvPolynomial Z ℂ := MvPolynomial.X (vars (.inl (i,j)))
  let Yp (i : Fin r) (j : Fin b) : MvPolynomial Z ℂ := MvPolynomial.X (vars (.inr (i,j)))
  let π (i : Fin r) := Equiv.swap s i
  let ren (i : Fin r) : MarkPairArm a b r ≃ MarkPairArm a b r :=
    Equiv.sumCongr (π i) (Equiv.refl _)
  let A (i : Fin r) := rawPairNormalConstraint Xp Yp i
  let Q (i : Fin r) := ((A i).submatrix (ren i ∘ pr) pc).det
  have hQeval (i : Fin r) (v : Z → ℂ) :
      eval v (Q i) = ((rawPairNormalConstraint
        (fun j k => v (vars (.inl (j,k)))) (fun j k => v (vars (.inr (j,k)))) i).submatrix
          (ren i ∘ pr) pc).det := by
    rw [show Q i = ((A i).submatrix (ren i ∘ pr) pc).det from rfl,(eval v).map_det]
    congr 1
    have hh := rawPairNormalConstraint_map Xp Yp i (eval v)
    ext j k
    simpa only [RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.submatrix_apply,Xp,Yp,A,MvPolynomial.eval_X]
      using congrFun (congrFun hh ((ren i ∘ pr) j)) (pc k)
  have hQN (i : Fin r) : Q i ≠ 0 := by
    let f : ((Fin r × Fin a) ⊕ (Fin r × Fin b)) → ℂ :=
      Sum.elim (fun t => x₀ (π i t.1) t.2) (fun t => y₀ (π i t.1) t.2)
    let v : Z → ℂ := Function.extend vars f (fun _ => 0)
    have hv (j) : v (vars j) = f j := Function.Injective.extend_apply vars.injective _ _ _
    have hM : (rawPairNormalConstraint
        (fun j k => v (vars (.inl (j,k)))) (fun j k => v (vars (.inr (j,k)))) i).submatrix
          (ren i ∘ pr) pc = (rawPairNormalConstraint x₀ y₀ s).submatrix pr pc := by
      ext j k
      simp only [Matrix.submatrix_apply,Function.comp_apply]
      cases hj : pr j with
      | inl l => simp only [ren,Equiv.sumCongr_apply,Sum.map_inl,rawPairNormalConstraint,hv,f,Sum.elim_inl,Sum.elim_inr,π,Equiv.swap_apply_self]
      | inr l =>
        cases l <;> simp only [ren,Equiv.sumCongr_apply,Sum.map_inr,Equiv.refl_apply,rawPairNormalConstraint,hv,f,Sum.elim_inl,Sum.elim_inr,π,Equiv.swap_apply_right]
    intro h
    exact hP (by rw [← hM,← hQeval,h,map_zero])
  let G := ∏ i, Xp i pa * (Yp i pb * Q i)
  have hG : G ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr fun i _ =>
      mul_ne_zero (MvPolynomial.X_ne_zero _) (mul_ne_zero (MvPolynomial.X_ne_zero _) (hQN i))
  refine ⟨G,hG,?_⟩
  intro v hv
  have hAll : ∀ i, v (vars (.inl (i,pa))) ≠ 0 ∧
      v (vars (.inr (i,pb))) ≠ 0 ∧ eval v (Q i) ≠ 0 := by
    simpa only [G,map_prod,Finset.prod_ne_zero_iff,Finset.mem_univ,true_implies,
      map_mul,mul_ne_zero_iff,Xp,Yp,MvPolynomial.eval_X] using hv
  have hh (i : Fin r) := actual_pair_and_radial_dimension_of_literal_rank
      (fun j k => v (vars (.inl (j,k)))) (fun j k => v (vars (.inr (j,k)))) i pa pb
      (hAll i).1 (hAll i).2.1 (by
        apply le_antisymm
        · exact rawPairNormalConstraint_rank_le _ _ _ _ _ (hAll i).1 (hAll i).2.1
        · have hr := Matrix.rank_of_det_ne_zero ((hQeval i v) ▸ (hAll i).2.2)
          rw [Fintype.card_fin] at hr
          exact hr ▸ Matrix.rank_submatrix_le _ _ _)
  exact ⟨fun i => ⟨(hAll i).1,(hAll i).2.1⟩,(hh s).1,fun i => (hh i).2⟩

#print axioms actual_all_pair_dimensions_guard
end RectangularH3.SharedSpine.Literal
