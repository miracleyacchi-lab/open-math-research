import SharedSpineFixedPAffineSeparatedRelink1159
import SharedSpineNormalAffineSchubertH3
import SharedSpineFixedPEntireNormalRelink1159

namespace RectangularH3.SharedSpine
open Matrix MvPolynomial LinearMap Module
variable {K B D : Type} [Field K] [CharZero K] [IsAlgClosed K]
    [Fintype D] [DecidableEq D] [Nonempty D] [DecidableEq B]
variable {b₀ k f d : ℕ}

/-- Exact same-mark incidence used by the scalar extension: Q-safe normal
frames, one invertible global change, all Eq.(3) tests, and genuinely
realized entire later normal planes on the same P taken from the first physical row. -/
theorem normalAffine_original_Q_schubert_realized_separated
    {G I : Type} [Fintype G] [Fintype I]
    (hfd : f ≤ d) (batch : Fin k → B) (first : B) (g : G → B)
    (go : I → B) (jo : I → Fin k)
    (hOut : ∀ i, batch (jo i) ≠ go i)
    (hWideOut : ∀ i, d + Fintype.card {a : Fin k // batch a = go i} * f ≤ b₀)
    (hres : ∀ j, k + Fintype.card {i : Fin k // batch i = batch j} * f ≤ b₀ + k)
    (hgLater : ∀ j, g j ≠ first) (hg : ∀ j, Nonempty (ActualBatchLabels batch (g j)))
    (hd : Fintype.card D = d)
    (hWidth : ∀ j, d * Fintype.card (ActualBatchLabels batch (g j)) ≤ b₀)
    (sel : FirstAffineRows batch first d ↪ Fin b₀)
    (r : FirstAffineRows batch first d → Dual K (Fin b₀ → K))
    (θ : FirstAffineRows batch first d → Dual K (D → K))
    (hr : LinearIndependent K r)
    (F₁ : (Fin b₀ → K) →ₗ[K] (Fin b₀ → K) × (D → K))
    (hP₀ : Function.Surjective ((LinearMap.snd K _ _).comp F₁))
    (Q : MvPolynomial (Fin k × (ReserveY b₀ k ⊕ D) × Fin f) K) (hQ : Q ≠ 0) :
    ∃ (E₁ : Dual K (Fin b₀ → K) ≃ₗ[K] Dual K (Fin b₀ → K))
      (C₁ : Dual K (Fin b₀ → K) →ₗ[K] Dual K (D → K))
      (x : NormalFrameAffineVars b₀ k f d D → K)
      (P : Matrix D (Fin b₀) K) (A₁ : Matrix (Fin b₀) (Fin b₀) K),
      P = ((LinearMap.snd K _ _).comp (firstBatchChangedRow E₁ C₁ F₁)).toMatrix' ∧
      A₁ = ((LinearMap.fst K _ _).comp (firstBatchChangedRow E₁ C₁ F₁)).toMatrix' ∧
      (∀ t, x (firstAffineFrameVar batch first t) =
          t.2.elim (fun j => E₁ (r t.1) (Pi.single j 1))
            (fun j => (θ t.1 + C₁ (r t.1)) (Pi.single j 1))) ∧
      IsUnit (affineNormalDecodedN x) ∧
      eval (fun t => fullNormalAffineFrame b₀ k f d hfd batch
        (affineNormalDecodedN x) (affineNormalDecodedH x) (affineNormalDecodedTail x)
        t.1 t.2.1 t.2.2) Q ≠ 0 ∧
      (∀ i, LinearIndependent K
          (fun (a : NormalScalarCrossRows batch (go i) d f) (y : Fin b₀) =>
            let p := scalarCrossOriginalIndex hfd batch (go i) (jo i) a
            x (.inr (.inl (p.1,.inl y,p.2))))) ∧
      ∃ lam : ∀ j, ActualBatchLabels batch (g j) → K,
      (∀ j, Function.Injective (lam j)) ∧
      ∀ j, ∃ A : Matrix (Fin b₀) (Fin b₀) K,
        (∀ i, Submodule.span K (Set.range (fun l : Fin d =>
          (fixedPCovectorOfRow (fun y => affineNormalDecodedH x i.val (.inl y) l)).coprod
            (fixedPCovectorOfRow (fun y => affineNormalDecodedH x i.val (.inr y) l)))) =
          (LinearMap.range ((A.toLin' - lam j i • LinearMap.id).prod P.toLin')).dualAnnihilator) ∧
        ∃ (μ : Fin b₀ → K) (v : Basis (Fin b₀) K (Fin b₀ → K)),
          Function.Injective μ ∧ ∀ i, (A - A₁) *ᵥ v i = μ i • v i := by
  classical
  let : Infinite K := Infinite.of_injective (fun n : ℕ => (n : K)) Nat.cast_injective
  obtain ⟨R,hR,hRead⟩ := normalAffine_schubert_and_scalar_directness hfd batch hres go jo hOut hWideOut Q hQ
  obtain ⟨E₁,C₁,x,P,A₁,hP,hA₁,hx,hFirst,lam,hSep,hRows⟩ :=
    normalAffine_original_first_and_all_later_Q_separated batch first g hgLater hg hd hWidth sel r θ hr F₁ hP₀ R hR
  obtain ⟨hN,hQ',hDirect⟩ := hRead x hx
  refine ⟨E₁,C₁,x,P,A₁,hP,hA₁,hFirst,hN,hQ',hDirect,lam,hSep,?_⟩
  intro j
  obtain ⟨A,E,hPivot,hEq,hRank,_,he⟩ := hRows j
  refine ⟨A,?_,he⟩
  intro i
  have h := fixedP_same_chart_entire_normal hd
    ((normalAffineBatchZ (f := f) (D := D) batch (g j)).map (eval x))
    ((normalAffineBatchTheta (b₀ := b₀) (f := f) batch (g j)).map (eval x))
    E hPivot P A (lam j) hEq hRank i
  have hz (l : Fin d) :
      ((normalAffineBatchZ (f := f) (D := D) batch (g j)).map (eval x)).row (i,l) =
        (fun y => affineNormalDecodedH x i.val (.inl y) l) := by
    funext y
    exact MvPolynomial.eval_X _
  have hθ (l : Fin d) :
      ((normalAffineBatchTheta (b₀ := b₀) (f := f) batch (g j)).map (eval x)).row (i,l) =
        (fun y => affineNormalDecodedH x i.val (.inr y) l) := by
    funext y
    exact MvPolynomial.eval_X _
  simpa only [hz,hθ] using h

#print axioms normalAffine_original_Q_schubert_realized_separated
end RectangularH3.SharedSpine
