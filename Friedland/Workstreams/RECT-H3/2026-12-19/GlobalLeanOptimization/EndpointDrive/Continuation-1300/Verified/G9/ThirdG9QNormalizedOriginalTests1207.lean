import ThirdG9QRawPayload1207
import ThirdG9QActualQuotient1207

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section

/-- The full Q normalized transpose kernel is read back from actual
bilinear tests, with chronological endpoints, original mark identities,
and the four distinguished physical pairs fixed by the raw Q chart. -/
theorem g9_q_normalized_kernel_of_original_tests1207
    {a b r c u : ℕ} {P Q : Fin c} {O E I J : Type*} [Fintype I] [Fintype J]
    (σ : Fin u ⊕ I ≃ Fin a) (τ : Fin u ⊕ J ≃ Fin b)
    (tag : Fin u ⊕ (O ⊕ Fin 3) ↪ Fin r) (p : G9BridgeRaw0453 a b r → ℂ)
    (l k : E → O) (rev : E → Bool)
    (w : G9PairRow0945 a b c P Q → ℂ) (hQ : Q ∈ ({P,Q} : Finset (Fin c))) :
    let x (m : Fin r) (i : Fin a) := p (.inl (.inl (m,i)))
    let y (m : Fin r) (j : Fin b) := p (.inl (.inr (m,j)))
    let X := fun i => x (tag (.inl i))
    let Y := fun i => y (tag (.inl i))
    let α := tag (.inr (.inr 0))
    let β := tag (.inr (.inr 1))
    let z := fun h => p (.inr (.inr h))
    let o := fun j => tag (.inr (.inl j))
    let F := g9PairSliceEval0945 w Q hQ
    (∀ i z, F (X i) z = 0) → (∀ i z, F z (Y i) = 0) →
    (g9OwnerHead1034 σ X).det ≠ 0 → (g9OwnerHead1034 τ Y).det ≠ 0 →
    (∀ j, F (x (o j)) (y (o j)) = 0) →
    (∀ e, if rev e then F (x (o (l e))) (y (o (k e))) = 0
                   else F (x (o (k e))) (y (o (l e))) = 0) →
    F (x α) (y α) = 0 → F (x β) (y β) = 0 → F (x α) z = 0 → F (x α) (y β) = 0 →
    (((g9NormalizedFamily0945 l k rev).map
      (eval (fun j => eval p (g9ActualQBridgePull0857 σ τ tag j))))ᵀ).mulVec
        (fun ij => w ⟨(σ (.inr ij.2),τ (.inr ij.1),Q),hQ⟩) = 0 := by
  classical
  dsimp only
  intro hl hr hX hY hOrd hEdge h00 h11 hVel hRev
  let x (m : Fin r) (i : Fin a) := p (.inl (.inl (m,i)))
  let y (m : Fin r) (j : Fin b) := p (.inl (.inr (m,j)))
  let z := fun h => p (.inr (.inr h))
  let X := fun i => x (tag (.inl i))
  let Y := fun i => y (tag (.inl i))
  let L := fun (z : Fin a → ℂ) => g9OwnerTail0453 (g9OwnerHead1034 σ X)
    (g9OwnerFoot1034 σ X) (fun i => z (σ (.inl i))) (fun i => z (σ (.inr i)))
  let R := fun (z : Fin b → ℂ) => g9OwnerTail0453 (g9OwnerHead1034 τ Y)
    (g9OwnerFoot1034 τ Y) (fun i => z (τ (.inl i))) (fun i => z (τ (.inr i)))
  let m : Matrix J I ℂ := Matrix.of (fun j i => w ⟨(σ (.inr i),τ (.inr j),Q),hQ⟩)
  have hzero (x' : Fin a → ℂ) (y' : Fin b → ℂ) (h : g9PairSliceEval0945 w Q hQ x' y' = 0) :
      (∑ ij : J × I, (R y' ij.1 * L x' ij.2) * m ij.1 ij.2) = 0 := by
    have hh := g9_q_transposed_quotient1207 σ τ X Y w hQ hl hr hX hY x' y'
    rw [h,mul_zero] at hh
    change dotProduct (R y') (Matrix.mulVec m (L x'))=0 at hh
    rw [←g9_norm_product_eq1034] at hh
    exact hh
  have hraw := g9_q_raw_payload1207 σ τ tag p
  change ∀ q : G9BridgeSlot0453 O J I, _ at hraw
  funext q
  change (∑ ij : J × I,
    ((g9NormalizedFamily0945 l k rev).map (eval (fun j => eval p (g9ActualQBridgePull0857 σ τ tag j)))) ij q *
      m ij.1 ij.2) = 0
  simp only [g9_norm_coefficient1034,g9NormX1034,g9NormY1034,g9NormV1034,g9NormW1034]
  rcases q with o|(e|n)
  · simpa only [hraw] using hzero (x (tag (.inr (.inl o)))) (y (tag (.inr (.inl o)))) (hOrd o)
  · cases hb : rev e
    · have he := hEdge e
      simp only [hb,Bool.false_eq_true,if_false] at he ⊢
      simpa only [hraw] using hzero (x (tag (.inr (.inl (k e))))) (y (tag (.inr (.inl (l e))))) he
    · have he := hEdge e
      simp only [hb,if_true] at he ⊢
      simpa only [hraw] using hzero (x (tag (.inr (.inl (l e))))) (y (tag (.inr (.inl (k e))))) he
  · fin_cases n
    · simpa [hraw,x,y] using hzero (x (tag (.inr (.inr 0)))) (y (tag (.inr (.inr 0)))) h00
    · simpa [hraw,x,y] using hzero (x (tag (.inr (.inr 1)))) (y (tag (.inr (.inr 1)))) h11
    · simpa [hraw,x,z] using hzero (x (tag (.inr (.inr 0)))) z hVel
    · simpa [hraw,x,y] using hzero (x (tag (.inr (.inr 0)))) (y (tag (.inr (.inr 1)))) hRev

end
end RectangularH3.ThirdG9
