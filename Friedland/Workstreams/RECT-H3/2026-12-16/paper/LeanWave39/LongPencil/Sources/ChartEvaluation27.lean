import EvaluationLoss27
import FortyEightBlockRank
import CutProducts26
import FunctionProduct27

/-! The rank theorem for product spaces reads as a statement about the
    restriction of the span of the product polynomials themselves. -/
namespace RectangularH3.FortyEight
open Module Set
variable {K E A I J : Type*} [CommRing K] [Field E] [Algebra K E]
  [Fintype I] [Fintype A] [Fintype J]

noncomputable def evaluatePolys27 (z : I → A → E) : MvPolynomial A E →ₗ[E] (I → E) :=
  LinearMap.pi (fun i => (MvPolynomial.aeval (z i) : MvPolynomial A E →ₐ[E] E).toLinearMap)

theorem evaluation_span_loss27 (D : Finset E) (z : I → A → E)
    (ha : AlgebraicIndependent K (fun q : I × A => z q.1 q.2))
    (p : J → MvPolynomial A (Algebra.adjoin K (D : Set E))) :
    let P := Submodule.span E (range fun j => MvPolynomial.map
      (algebraMap (Algebra.adjoin K (D : Set E)) E) (p j))
    min (finrank E P) (Fintype.card I - D.card) ≤ finrank E (P.map (evaluatePolys27 z)) := by
  let f (j : J) := MvPolynomial.map (algebraMap (Algebra.adjoin K (D : Set E)) E) (p j)
  change min (finrank E (Submodule.span E (range f))) _ ≤
    finrank E ((Submodule.span E (range f)).map (evaluatePolys27 z))
  obtain ⟨B,b,hi,hspan,hl⟩ := exists_linearIndependent' E f
  let _ := Fintype.ofInjective b hi
  have h := evaluation_loss27 (K := K) (E := E) (A := A) (I := I) (J := B) D z ha (p ∘ b) hl
  rw [← hspan,finrank_span_eq_card hl,Submodule.map_span,← range_comp]
  let M : Matrix I B E := Matrix.of (coefRows26 z (p ∘ b))
  have hr : (evaluatePolys27 z) ∘ f ∘ b = M.col := by
    funext k i
    exact MvPolynomial.eval_map _ _ _
  rw [hr]
  exact h.trans (coordinate_rank_le (Matrix.transpose M))

#print axioms evaluation_span_loss27
end RectangularH3.FortyEight

/-! The exact moving-cut loss bound (8) in pivot coordinates.
    The base parent forms and every selected mark are distinct kinds
    of input: only the marks must be independent over the base ring. -/
namespace RectangularH3.FortyEight
open Set Algebra Module
variable {K E A I T : Type*} [CommRing K] [Field E]
  [Algebra K E] [Fintype I] [Fintype A] [Fintype T]

theorem chart_evaluation27 (q l : T → ℕ) (pivot : ∀ t, Fin (l t) ↪ Fin (q t))
    (Y : ∀ t, Matrix (Fin (q t)) (Fin (l t)) E)
    (hpiv : ∀ t, (Y t).submatrix (pivot t) id = 1)
    (parent : ∀ t, Fin (q t) → A → K) (z : I → A → E)
    (hz : AlgebraicIndependent K (fun q : I × A => z q.1 q.2)) :
    let P := Submodule.span E (Set.range (fun j : ∀ t, Fin (l t) => ∏ t,
      polyForm26 (fun a => ∑ s, Y t s (j t) * algebraMap K E (parent t s a))))
    min (finrank E P) (Fintype.card I - ∑ t, (q t-l t)*l t) ≤
       finrank E (P.map (evaluatePolys27 z)) := by
  classical
  obtain ⟨D,hD,p,hp⟩ := chart_product_budget26 q l pivot Y hpiv parent
  have hh := evaluation_span_loss27 (K := K) (E := E) (A := A) (I := I) D z hz p
  dsimp only at hh ⊢
  rw [funext hp] at hh
  exact (min_le_min_left _ (Nat.sub_le_sub_left hD _)).trans hh

#print axioms chart_evaluation27
end RectangularH3.FortyEight

/-! The domain of the evaluated polynomials embeds into the very same
    function space as the genuine products of cut linear forms.
    No independent sample or second choice of cuts is used. -/
namespace RectangularH3.FortyEight
open Set Module MvPolynomial
variable {K E A I : Type*} [CommRing K] [Field E] [Infinite E]
  [Algebra K E] [Fintype I] [Fintype A] {n : ℕ}

noncomputable def evaluationOn27 (z : I → A → E) : ((A → E) → E) →ₗ[E] (I → E) where
  toFun f i := f (z i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem chart_kernel27 (q l : Fin n → ℕ) (pivot : ∀ t, Fin (l t) ↪ Fin (q t))
    (Y : ∀ t, Matrix (Fin (q t)) (Fin (l t)) E)
    (hpiv : ∀ t, (Y t).submatrix (pivot t) id = 1)
    (parent : ∀ t, Fin (q t) → A → K)
    (C : Fin n → Submodule E (Dual E (A → E)))
    (hC : ∀ t, C t = Submodule.span E (range fun j => ∑ s,
      Y t s j • dotProductBilin E E (algebraMap K E ∘ parent t s)))
    (z : I → A → E) (hz : AlgebraicIndependent K (fun q : I × A => z q.1 q.2)) :
    min (finrank E (productSpace C)) (Fintype.card I - ∑ t, (q t-l t)*l t) ≤
      finrank E ((productSpace C).map (evaluationOn27 z)) := by
  classical
  let g (t : Fin n) (j : Fin (l t)) := ∑ s,
    Y t s j • dotProductBilin E E (algebraMap K E ∘ parent t s)
  let w (t : Fin n) (j : Fin (l t)) (a : A) :=
    ∑ s, Y t s j * algebraMap K E (parent t s a)
  have hw (t : Fin n) (j : Fin (l t)) : dotProductBilin E E (w t j) = g t j := by
    have he : w t j = ∑ s, Y t s j • (algebraMap K E ∘ parent t s) := by
      funext a
      simp only [w,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply]
    rw [he,map_sum]
    simp only [map_smul,g]
  let p (j : ∀ t, Fin (l t)) := ∏ t, polyForm26 (w t (j t))
  let P := Submodule.span E (range p)
  have hpol (j : ∀ t, Fin (l t)) : polyToFunction27 (p j) = prodForm (fun t => g t (j t)) := by
    funext x
    change aeval x (∏ t, polyForm26 (w t (j t))) = ∏ t, g t (j t) x
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro t _
    rw [← hw]
    exact polyToFunction_form27 (w t (j t)) x
  have he : productSpace C = P.map polyToFunction27 := by
    rw [product_span_basis27 C l g hC,Submodule.map_span,← range_comp]
    exact congrArg (fun f => Submodule.span E (range f)) (funext hpol).symm
  have h := chart_evaluation27 (K := K) (E := E) q l pivot Y hpiv parent z hz
  rw [he,← (Submodule.equivMapOfInjective _ polyToFunction_inj27 P).finrank_eq,
    ← Submodule.map_comp]
  exact h

#print axioms chart_kernel27
end RectangularH3.FortyEight
