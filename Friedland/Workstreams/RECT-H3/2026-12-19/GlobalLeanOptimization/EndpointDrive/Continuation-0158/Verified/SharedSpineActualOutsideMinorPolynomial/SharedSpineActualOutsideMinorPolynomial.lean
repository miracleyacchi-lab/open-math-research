import SharedSpineActualSupportMinorPoly
import SharedSpineActualFreeNormalPoly
import SharedSpineActualOutsideRows

namespace RectangularH3.SharedSpine.Literal
open Matrix MvPolynomial LinearMap

/-- The outside minor is a literal pair-velocity matrix multiplied by the
selected original third columns, in the existing raw coordinate ring. -/
noncomputable def actual_outside_minor_polynomial
    {Z : Type} {a b c w : ℕ}
    (N : RawIndex a b c → MvPolynomial Z ℂ)
    (x : Fin a → MvPolynomial Z ℂ) (y : Fin b → MvPolynomial Z ℂ)
    (z : Fin w → Fin c → MvPolynomial Z ℂ)
    (ρ : Fin w → Vel a b) : MvPolynomial Z ℂ :=
  (actual_support_restrict_poly N x y ρ * Matrix.of (fun k l => z l k)).det

theorem actual_outside_minor_polynomial_eval
    {Z : Type} {a b c w : ℕ}
    (N : RawIndex a b c → MvPolynomial Z ℂ)
    (x : Fin a → MvPolynomial Z ℂ) (y : Fin b → MvPolynomial Z ℂ)
    (z : Fin w → Fin c → MvPolynomial Z ℂ)
    (ρ : Fin w → Vel a b) (v : Z → ℂ) :
    eval v (actual_outside_minor_polynomial N x y z ρ) =
      Matrix.det (Matrix.of (fun i j : Fin w =>
        rawNormal (fun t => eval v (N t)) (fun k => eval v (z j k))
          (pairD (fun k => eval v (x k)) (ρ i).1 (fun k => eval v (y k)) (ρ i).2))) := by
  classical
  unfold actual_outside_minor_polynomial
  rw [(eval v).map_det]
  change ((actual_support_restrict_poly N x y ρ * Matrix.of (fun k l => z l k)).map (eval v)).det = _
  rw [Matrix.map_mul, actual_support_restrict_poly_eval]
  congr 1
  ext i j
  rw [Matrix.mul_apply,Matrix.of_apply,rawNormal_apply]
  simp only [actual_static_support_restriction,Matrix.map_apply,Matrix.of_apply,
    Fintype.sum_prod_type,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro k _
  exact mul_assoc _ _ _

/-- Preserve exactly the outside determinant while moving a seed
normal to the chosen original free-normal chart. -/
theorem actual_outside_minor_transfer
    {Z q₁ q₂ : Type} [Fintype q₁] [Fintype q₂]
    {a b c r w : ℕ}
    (X : Fin r → Fin a → MvPolynomial Z ℂ)
    (Y : Fin r → Fin b → MvPolynomial Z ℂ)
    (Z₃ : Fin r → Fin c → MvPolynomial Z ℂ)
    (i : Fin r) (j : Fin w → Fin r) (ρ : Fin w → Vel a b)
    (P₁ : Matrix (RawIndex a b c) q₁ (MvPolynomial Z ℂ))
    (P₂ : Matrix (RawIndex a b c) q₂ (MvPolynomial Z ℂ))
    (B₁ B₂ : MvPolynomial Z ℂ) (hB₂ : B₂ ≠ 0)
    (h1 : ∀ v : Z → ℂ, eval v B₁ ≠ 0 → ∀ u,
      (originalNormalMvMatrix X Y Z₃).map (eval v) *ᵥ (P₁.map (eval v) *ᵥ u) = 0)
    (h2 : ∀ v : Z → ℂ, eval v B₂ ≠ 0 → ∀ N,
      (originalNormalMvMatrix X Y Z₃).map (eval v) *ᵥ N = 0 →
      ∃ u, P₂.map (eval v) *ᵥ u = N)
    (v₀ : Z → ℂ) (u₀ : q₁ → ℂ) (hB₁₀ : eval v₀ B₁ ≠ 0)
    (hM : Matrix.det (Matrix.of (fun k l : Fin w =>
      rawNormal (P₁.map (eval v₀) *ᵥ u₀) (fun s => eval v₀ (Z₃ (j l) s))
        (pairD (fun s => eval v₀ (X i s)) (ρ k).1 (fun s => eval v₀ (Y i s)) (ρ k).2))) ≠ 0) :
    ∃ (v : Z → ℂ) (u : q₂ → ℂ), eval v B₂ ≠ 0 ∧
      Matrix.det (Matrix.of (fun k l : Fin w =>
        rawNormal (P₂.map (eval v) *ᵥ u) (fun s => eval v (Z₃ (j l) s))
          (pairD (fun s => eval v (X i s)) (ρ k).1 (fun s => eval v (Y i s)) (ρ k).2))) ≠ 0 := by
  classical
  let N := P₁ *ᵥ (MvPolynomial.C ∘ u₀)
  let Q := actual_outside_minor_polynomial N (X i) (Y i) (Z₃ ∘ j) ρ
  have hNe (v : Z → ℂ) : (fun s => eval v (N s)) = P₁.map (eval v) *ᵥ u₀ := by
    funext s
    simp [N,Matrix.mulVec,dotProduct]
  have hQ (v : Z → ℂ) := actual_outside_minor_polynomial_eval N (X i) (Y i) (Z₃ ∘ j) ρ v
  have hq : eval v₀ Q ≠ 0 := by simpa only [Q,hQ,hNe,Function.comp_apply] using hM
  have hQ0 : Q ≠ 0 := fun h => hq (by rw [h,map_zero])
  have hB1 : B₁ ≠ 0 := fun h => hB₁₀ (by rw [h,map_zero])
  have hc : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  obtain ⟨v,hv⟩ : ∃ v : Z → ℂ, eval v (B₁*(B₂*Q)) ≠ 0 := by
    by_contra! h
    exact mul_ne_zero hB1 (mul_ne_zero hB₂ hQ0)
      (MvPolynomial.funext fun v => (h v).trans (map_zero _).symm)
  have hv' : eval v B₁ * (eval v B₂ * eval v Q) ≠ 0 := by simpa only [map_mul] using hv
  have hv1 := left_ne_zero_of_mul hv'
  have hv2 := left_ne_zero_of_mul (right_ne_zero_of_mul hv')
  obtain ⟨u,hu⟩ := h2 v hv2 _ (h1 v hv1 u₀)
  refine ⟨v,u,hv2,?_⟩
  rw [hu]
  have hQv := right_ne_zero_of_mul (right_ne_zero_of_mul hv')
  simpa only [Q,hQ,hNe,Function.comp_apply] using hQv

#print axioms actual_outside_minor_polynomial_eval
#print axioms actual_outside_minor_transfer
end RectangularH3.SharedSpine.Literal
