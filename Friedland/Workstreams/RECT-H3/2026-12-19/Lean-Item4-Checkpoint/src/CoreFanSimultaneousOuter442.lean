import CoreFanActualStack416
import CoreFanActualRadialIdentity441

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap RectangularH3.Contact
open RectangularH3.Projective.MotionLift
noncomputable section

/-- All numerator columns of the old support and the selected enlarged
intersection sections solve one polynomial outer kernel on the same
rational physical arc; the latter also solve both marked equations. -/
theorem simultaneous_outer_sections442 {a b c r : ℕ} {σ : Type*}
    (inc : Arm293 a b c r → σ) (word : Fiber293 a b c → MvPolynomial σ ℂ) :
    ∃ d, ∃ B : Matrix (Fin d) (Fin a × Fin b) (MvPolynomial σ ℂ),
      Generic (fun x₀ : σ → ℂ =>
        (∀ z : Fin a × Fin b → ℂ,
          z∈ker (B.map (eval x₀)).mulVecLin ↔ dotProductEquiv ℂ (Fin a × Fin b) z∈
             (extendedContact308 inc word x₀).dualAnnihilator) ∧
        ∀ (m v : Mark293 a b c r) (x : ℂ → σ → ℂ)
          (p q : σ → Polynomial ℂ) (e : Polynomial ℂ),
          x 0=x₀ → e.eval 0≠0 → (∀ j, (q j).eval 0≠0) →
          (∀ t, e.eval t≠0 → ∀ j, (q j).eval t * x t j=(p j).eval t) →
          (∀ t, e.eval t≠0 → x t ∘ inc=literalMarkPack294 (affineMarks357 m v t)) →
          (∀ t, e.eval t≠0 → literalJac293 (literalMarkOf294 (x t ∘ inc)) *ᵥ
            (fun i => eval (x t) (word i))=0) →
          ∀ (U : Matrix (Fiber293 a b c) Unit (Polynomial ℂ)) (s : ℂ → ℂ),
          (∀ t, e.eval t≠0 → atParam (polynomialWordSlice419 U) t =
             s t • slices293 (fun i => eval (x t) (word i))) →
          let Z := ker (B.map (eval x₀)).mulVecLin
          ∃ M : Matrix (Fin d) (Fin a × Fin b) (Polynomial ℂ),
            ker (atParam M 0).mulVecLin=Z ∧ M*polynomialWordSlice419 U=0 ∧
            (∀ z : Z, ∃ V : Matrix (Fin a × Fin b) Unit (Polynomial ℂ),
              (atParam V 0).col ()=z.val ∧ M*V=0) ∧
            ∀ (i : Fin r) (z : Z), fixedPairMatrix364 m i *ᵥ z.val=0 →
              ∃ V : Matrix (Fin a × Fin b) Unit (Polynomial ℂ), (atParam V 0).col ()=z.val ∧
                M*V=0 ∧ movingPairPoly376 m v i*V=0 ∧ (movingRadials421 m v).transpose*V=0) := by
  classical
  obtain ⟨d,B,g,hg,hOpen⟩ := actual_flag_stack_arc416 inc word
  refine ⟨d,B,g,hg,?_⟩
  intro x₀ hx₀
  have hBase := hOpen x₀ hx₀
  refine ⟨hBase.1,?_⟩
  intro m v x p q e h0 he hq hCoord hMarks hCon U s hRead
  obtain ⟨M,eM,heM,hK,hK0,hExt,hS⟩ := hBase.2 m v x p q e h0 he hq hCoord hMarks
  obtain ⟨eG,heG,hG⟩ := rational_guard_pullback314 g x p q e he hq hCoord (by rwa [h0])
  let E := (e*eM)*eG
  have hE : E.eval 0≠0 := by simp [E,Polynomial.eval_mul,he,heM,heG]
  have hNon (t : ℂ) (ht : E.eval t≠0) : e.eval t≠0 ∧ eM.eval t≠0 ∧ eG.eval t≠0 := by
    have hh : (e.eval t * eM.eval t)*eG.eval t≠0 := by simpa [E,Polynomial.eval_mul] using ht
    exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul hh),
      right_ne_zero_of_mul (left_ne_zero_of_mul hh),right_ne_zero_of_mul hh⟩
  have hFlag (t : ℂ) (ht : E.eval t≠0) := (hOpen (x t) (hG t (hNon t ht).2.2)).1
  have hKer (t : ℂ) (ht : E.eval t≠0) := hK t (hNon t ht).2.1
  have hMark (t : ℂ) (ht : E.eval t≠0) := hMarks t (hNon t ht).1
  have hU := actual_word_solves_outer419 inc word B M U x E hE s
    (fun t ht => hRead t (hNon t ht).1) hKer hFlag (fun t ht => hCon t (hNon t ht).1)
  refine ⟨M,hK0,hU,hExt,?_⟩
  intro i z hz
  have hm0 : affineMarks357 m v 0=m := by cases m; simp [affineMarks357]
  obtain ⟨V,hV,hMV,hPV⟩ := hS i z (by rwa [hm0])
  refine ⟨V,hV,hMV,hPV,?_⟩
  exact actual_outer_radial_identity441 inc word B m v x E hE M V hMV hMark hKer hFlag

#print axioms simultaneous_outer_sections442
end
end RectangularH3.FortyEight.SmallWide
