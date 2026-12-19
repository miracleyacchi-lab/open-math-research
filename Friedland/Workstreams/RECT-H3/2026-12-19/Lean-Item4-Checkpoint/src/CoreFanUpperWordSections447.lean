import CoreFanUpperGuardedIncidence446
import CoreFanSimultaneousOuter442

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap RectangularH3.Contact
open RectangularH3.Projective.MotionLift
noncomputable section

def upperRawPoint447 {a b c r : ℕ} {I J : Type*} [Fintype I] [DecidableEq I]
    (s : I ⊕ J ≃ Fiber293 a b c) (m : Mark293 a b c r)
    (T : Matrix (Fin a × Fin b) (Fin c) ℂ) : Arm293 a b c r ⊕ J → ℂ :=
  Sum.elim (literalMarkPack294 m) (fun j =>
    (eval (Sum.elim (literalMarkPack294 m) (fun _ : J => 0)) (fanRawPolyDen307 s))⁻¹*
      T (s (.inr j)).1 (s (.inr j)).2)

/-- Acquire the common outer sections along every prescribed conormal
arc, at the original fixed Gram point and with the exact prescribed
first coefficient read inside that same outer kernel. -/
theorem actual_upper_word_sections447 {a b c r : ℕ} {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J]
    (s : I ⊕ J ≃ Fiber293 a b c)
    (hR : ∀ u : Arm293 a b c r → ℂ,
      ((literalJacPoly294 a b c r).map (eval u)).rank ≤ Fintype.card I) :
    ∃ k, ∃ B : Matrix (Fin k) (Fin a × Fin b) (MvPolynomial (Arm293 a b c r ⊕ J) ℂ),
      ∃ g : MvPolynomial (Arm293 a b c r ⊕ J) ℂ, g≠0 ∧
      ∀ (m : Mark293 a b c r) (T : Matrix (Fin a × Fin b) (Fin c) ℂ),
        let x₀ := upperRawPoint447 s m T
        eval x₀ g≠0 →
        eval (Sum.elim (literalMarkPack294 m) (fun _ : J => 0)) (fanRawPolyDen307 s)≠0 →
        let Z := ker (B.map (eval x₀)).mulVecLin
        (∀ z, z∈Z ↔ dotProductEquiv ℂ (Fin a × Fin b) z∈
          (extendedContact308 Sum.inl (fanRawWord307 s) x₀).dualAnnihilator) ∧
        ∀ D : Matrix (Fin a × Fin b) (Fin c) ℂ,
          (∃ (v : Mark293 a b c r) (N : Matrix (Fiber293 a b c) Unit (Polynomial ℂ)) (d : Polynomial ℂ),
            (∀ i, pairMotion362 v i∈ker (literalBorderFirst365 m T i)) ∧
            d.eval 0=1 ∧ pCoeff 0 N=(Matrix.of fun p _ => T p.1 p.2) ∧
            pCoeff 1 N=d.coeff 1 • (Matrix.of fun p _ => T p.1 p.2)+(Matrix.of fun p _ => D p.1 p.2) ∧
            ∀ t, d.eval t≠0 → literalJac293 (affineMarks357 m v t) *
              ((d.eval t)⁻¹ • atParam N t)=0) →
          ∃ (v : Mark293 a b c r) (M : Matrix (Fin k) (Fin a × Fin b) (Polynomial ℂ))
            (N : Matrix (Fin a × Fin b) (Fin c) (Polynomial ℂ)) (δ : ℂ),
            (∀ i, pairMotion362 v i∈ker (literalBorderFirst365 m T i)) ∧
            ker (atParam M 0).mulVecLin=Z ∧ M*N=0 ∧ atParam N 0=T ∧ pCoeff 1 N=δ • T+D ∧
            (∀ z : Z, ∃ V : Matrix (Fin a × Fin b) Unit (Polynomial ℂ),
              (atParam V 0).col ()=z.val ∧ M*V=0) ∧
            ∀ (i : Fin r) (z : Z), fixedPairMatrix364 m i *ᵥ z.val=0 →
              ∃ V : Matrix (Fin a × Fin b) Unit (Polynomial ℂ), (atParam V 0).col ()=z.val ∧
                M*V=0 ∧ movingPairPoly376 m v i*V=0 ∧ (movingRadials421 m v).transpose*V=0 := by
  classical
  obtain ⟨k,B,g,hg,hOpen⟩ := simultaneous_outer_sections442
    (Sum.inl : Arm293 a b c r → Arm293 a b c r ⊕ J) (fanRawWord307 s)
  refine ⟨k,B,g,hg,?_⟩
  intro m T
  dsimp only
  intro hG hD
  let x₀ := upperRawPoint447 s m T
  have hOpen0 := hOpen x₀ hG
  refine ⟨hOpen0.1,?_⟩
  intro D hArc
  obtain ⟨v,U,d,E,x,p,q,hT,hd,hE,hq,hx,hU0,hU1,hPath⟩ :=
    actual_upper_guarded_incidence446 s m T D hR hArc g hD hG
  have hCon (t : ℂ) (ht : E.eval t≠0) :
      literalJac293 (literalMarkOf294 (x t ∘ Sum.inl)) *ᵥ
        (fun i => eval (x t) (fanRawWord307 s i))=0 := by
    obtain ⟨_,_,hJ,hM,_,hW⟩ := hPath t ht
    rw [hM,literalMarkOf_pack294,hW]
    funext i
    exact congrFun (congrFun hJ i) ()
  have hW (t : ℂ) (ht : E.eval t≠0) :
      atParam (polynomialWordSlice419 U) t=
        d.eval t • slices293 (fun i => eval (x t) (fanRawWord307 s i)) := by
    obtain ⟨hd',_,_,_,_,hVal⟩ := hPath t ht
    rw [hVal]
    ext i j
    change (U (i,j) ()).eval t = d.eval t*((d.eval t)⁻¹*(U (i,j) ()).eval t)
    rw [← mul_assoc,mul_inv_cancel₀ hd',one_mul]
  obtain ⟨M,hM,hMN,hExt,hLabel⟩ := hOpen0.2 m v x p q E hx hE hq
    (fun t ht => (hPath t ht).2.2.2.2.1)
    (fun t ht => (hPath t ht).2.2.2.1) hCon U (fun t => d.eval t) hW
  refine ⟨v,M,polynomialWordSlice419 U,d.coeff 1,hT,hM,hMN,?_ ,?_ ,hExt,hLabel⟩
  · ext i j
    have hh := congrFun (congrFun hU0 (i,j)) ()
    change (U (i,j) ()).eval 0 = T i j
    simpa only [atParam,Matrix.map_apply,polynomialWordSlice419,Matrix.of_apply,
      pCoeff,Polynomial.coeff_zero_eq_eval_zero] using hh
  · ext i j
    exact congrFun (congrFun hU1 (i,j)) ()

#print axioms actual_upper_word_sections447
end
end RectangularH3.FortyEight.SmallWide
