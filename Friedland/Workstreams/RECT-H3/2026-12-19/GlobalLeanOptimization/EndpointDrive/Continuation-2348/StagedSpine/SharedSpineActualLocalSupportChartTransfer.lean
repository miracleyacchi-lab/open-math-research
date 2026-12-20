import SharedSpineActualOriginalNormalMvChart
import SharedSpineActualSupportMinorPoly
import SharedSpineSchubertSimultaneousPullback

namespace RectangularH3.SharedSpine.Literal
open Matrix MvPolynomial Module LinearMap

/-- Move a witness of local support rank from its own original normal
chart into the chosen target chart. The original raw normal is kept
exactly when switching to the target coordinates. -/
theorem actual_local_support_witness_transfer_between_normal_charts
    {Z I q₁ q₂ : Type} [Fintype I] [Fintype q₁] [Fintype q₂]
    {a b c r w : ℕ} (i : Fin r)
    (x : Fin r → Fin a → MvPolynomial Z ℂ)
    (y : Fin r → Fin b → MvPolynomial Z ℂ)
    (z : Fin r → Fin c → MvPolynomial Z ℂ)
    (ρ : I → Vel a b)
    (P₁ : Matrix (RawIndex a b c) q₁ (MvPolynomial Z ℂ))
    (P₂ : Matrix (RawIndex a b c) q₂ (MvPolynomial Z ℂ))
    (B₁ B₂ G : MvPolynomial Z ℂ) (hB₂ : B₂ ≠ 0)
    (h1 : ∀ v : Z → ℂ, eval v B₁ ≠ 0 → ∀ u,
      (originalNormalMvMatrix x y z).map (eval v) *ᵥ ((P₁.map (eval v)) *ᵥ u) = 0)
    (h2 : ∀ v : Z → ℂ, eval v B₂ ≠ 0 → ∀ N,
      (originalNormalMvMatrix x y z).map (eval v) *ᵥ N = 0 →
      ∃ u, (P₂.map (eval v)) *ᵥ u = N)
    (v₀ : Z → ℂ) (u₀ : q₁ → ℂ) (hB₁₀ : eval v₀ B₁ ≠ 0) (hG₀ : eval v₀ G ≠ 0)
    (hW : (actual_static_support_restriction (P₁.map (eval v₀) *ᵥ u₀)
      (fun j => eval v₀ (x i j)) (fun j => eval v₀ (y i j)) ρ).rank = w) :
    ∃ (v : Z → ℂ) (u : q₂ → ℂ), eval v B₂ ≠ 0 ∧ eval v G ≠ 0 ∧
      (P₂.map (eval v)) *ᵥ u = (P₁.map (eval v)) *ᵥ u₀ ∧
      w ≤ (actual_static_support_restriction (P₂.map (eval v) *ᵥ u)
        (fun j => eval v (x i j)) (fun j => eval v (y i j)) ρ).rank := by
  classical
  let N := P₁ *ᵥ (MvPolynomial.C ∘ u₀)
  have hEval (v : Z → ℂ) : (fun s => eval v (N s)) = (P₁.map (eval v)) *ᵥ u₀ := by
    funext s
    simp [N,Matrix.mulVec,dotProduct]
  obtain ⟨n,q,hq,er,ec,H,hH,-,hRead⟩ := actual_support_minor_polynomial_guard (w := w)
    N (x i) (y i) ρ v₀ (by rwa [hEval])
  have hB₁ : B₁ ≠ 0 := fun h => hB₁₀ (by rw [h,map_zero])
  have hG : G ≠ 0 := fun h => hG₀ (by rw [h,map_zero])
  let L := B₁*(B₂*(G*H))
  have hL : L ≠ 0 := mul_ne_zero hB₁ (mul_ne_zero hB₂ (mul_ne_zero hG hH))
  have cInf : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  have hEx : ∃ v : Z → ℂ, eval v L ≠ 0 := by
    by_contra! hn
    apply hL
    exact MvPolynomial.funext fun v => (hn v).trans (map_zero _).symm
  obtain ⟨v,hv⟩ := hEx
  have hV : eval v B₁ * (eval v B₂ * (eval v G * eval v H)) ≠ 0 := by
    simpa only [L,map_mul] using hv
  have hv₁ := left_ne_zero_of_mul hV
  have hv₂ := left_ne_zero_of_mul (right_ne_zero_of_mul hV)
  have hvG := left_ne_zero_of_mul (right_ne_zero_of_mul (right_ne_zero_of_mul hV))
  have hvH := right_ne_zero_of_mul (right_ne_zero_of_mul (right_ne_zero_of_mul hV))
  obtain ⟨u,hu⟩ := h2 v hv₂ _ (h1 v hv₁ u₀)
  have hdet := hRead v
  rw [hEval,← hu] at hdet
  have hD := Matrix.rank_of_det_ne_zero (hdet ▸ hvH)
  have hle := Matrix.rank_submatrix_le (actual_static_support_restriction
    ((P₂.map (eval v)) *ᵥ u) (fun j => eval v (x i j)) (fun j => eval v (y i j)) ρ)
    (fun j => er (.inl j)) (fun j => ec (.inl j))
  rw [hD,Fintype.card_fin] at hle
  exact ⟨v,u,hv₂,hvG,hu,hle⟩

#print axioms actual_local_support_witness_transfer_between_normal_charts
end RectangularH3.SharedSpine.Literal
