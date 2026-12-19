import CoreFanFrozenBorderFirst545

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial Polynomial LinearMap RectangularH3.Projective.MotionLift
noncomputable section
variable {a b c r : ℕ}

private theorem frozen_stack_smul548
    (P : Fin r → Matrix (Fin a × Fin b) (PairArm300 a b) ℂ)
    (T : Matrix (Fin a × Fin b) (Fin c) ℂ) (W : Matrix (Fin a × Fin b) (Fin r) ℂ)
    (d : ℂ) :
    frozenWordStack542 P (d • T) (d • W)=d • frozenWordStack542 P T W := by
  classical
  have hz : frozenWordStack542 P (0 : Matrix (Fin a × Fin b) (Fin c) ℂ)
      (0 : Matrix (Fin a × Fin b) (Fin r) ℂ) = 0 := by
    apply Matrix.ext
    rintro ⟨i,j⟩ (⟨k,s⟩|k)
    · rcases j with j|j
      · cases s <;> simp [frozenWordStack542,frozenWordBorder542,Matrix.col]
      · rcases s with s|s
        · cases j <;> cases s <;> simp [frozenWordStack542,frozenWordBorder542,Matrix.col]
        · simp [frozenWordStack542,frozenWordBorder542,Matrix.col]
    · simp [frozenWordStack542]
  simpa only [add_zero,hz] using frozen_word_stack_linear544 P T 0 W 0 d

/-- Exact cleared border on the same original Gram arc. The moving
Hessian uses the read word, not a reconstructed third-axis jet. -/
theorem frozen_actual_arc548 {σ I : Type*} {D : I → Type*} [∀ i, Fintype (D i)]
    (inc : Arm293 a b c r → σ) (f : Fiber293 a b c → MvPolynomial σ ℂ)
    (x : ℂ → σ → ℂ) (B : (i : I) → D i → Fin a × Fin b → ℂ)
    (s : Fin r → I) (P : Fin r → Matrix (Fin a × Fin b) (PairArm300 a b) ℂ)
    (T : Matrix (Fin a × Fin b) (Fin c) ℂ[X]) (N : Matrix ((i : I) × D i) Unit ℂ[X])
    (den guard : ℂ[X])
    (hArc : ∀ t, guard.eval t≠0 →
      let Xt := slices293 (fun p => eval (x t) (f p))
      den.eval t≠0 ∧
      (∀ i, (pairPoly300 (c:=c) i).map (eval (x t ∘ inc))=P i) ∧
      (den.eval t) • Xt = atParam T t ∧
      (den.eval t) • (Xt*(Matrix.of (literalMarkOf294 (x t ∘ inc)).z).transpose) =
        (pairValues B (atParam N t)).submatrix _root_.id s) :
    let A := frozenWordStack542 (fun i => (P i).map Polynomial.C) T
      ((gaugeWordNumerator293 B N).submatrix _root_.id s)
    ∀ t, guard.eval t≠0 →
      atParam A t=(den.eval t) • ((extendedStack308 inc f).map (eval (x t))) := by
  dsimp only
  intro t ht
  let Xt := slices293 (fun p => eval (x t) (f p))
  let Z := (Matrix.of (literalMarkOf294 (x t ∘ inc)).z).transpose
  obtain ⟨_,hP,hT,hW⟩ := hArc t ht
  rw [frozen_word_stack_param544,frozen_word_stack_eval543]
  have hPP : (fun i => (pairPoly300 (c:=c) i).map (eval (x t ∘ inc)))=P := funext hP
  have hWP : atParam ((gaugeWordNumerator293 B N).submatrix _root_.id s) t =
      (pairValues B (atParam N t)).submatrix _root_.id s := by
    change (atParam (gaugeWordNumerator293 B N) t).submatrix _root_.id s=_
    rw [gauge_word_at293]
  rw [hWP,hPP,← hT,← hW]
  exact frozen_stack_smul548 P Xt (Xt*Z) (den.eval t)

#print axioms frozen_actual_arc548
end
end RectangularH3.FortyEight.SmallWide
