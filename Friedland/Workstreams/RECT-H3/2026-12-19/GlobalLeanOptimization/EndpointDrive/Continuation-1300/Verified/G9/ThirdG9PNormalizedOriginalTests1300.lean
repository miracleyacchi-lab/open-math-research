import ThirdG9PRawPayload1300
import ThirdG9PActualQuotient1300

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section

/-- The full P normalized transpose kernel is read back from actual
bilinear tests, with chronological endpoints, original mark identities,
and the four distinguished physical pairs fixed by the raw P chart. -/
theorem g9_p_normalized_kernel_of_original_tests1300
    {a b r c u : ℕ} {P Q : Fin c} {O E I J : Type*} [Fintype I] [Fintype J]
    (σ : Fin u ⊕ I ≃ Fin a) (τ : Fin u ⊕ J ≃ Fin b)
    (tag : Fin u ⊕ (O ⊕ Fin 3) ↪ Fin r) (p : G9BridgeRaw0453 a b r → ℂ)
    (l k : E → O) (rev : E → Bool)
    (w : G9PairRow0945 a b c P Q → ℂ) (hP : P ∈ ({P,Q} : Finset (Fin c))) :
    let x (m : Fin r) (i : Fin a) := p (.inl (.inl (m,i)))
    let y (m : Fin r) (j : Fin b) := p (.inl (.inr (m,j)))
    let X := fun i => x (tag (.inl i))
    let Y := fun i => y (tag (.inl i))
    let α := tag (.inr (.inr 0))
    let β := tag (.inr (.inr 1))
    let z := fun h => p (.inr (.inl h))
    let o := fun j => tag (.inr (.inl j))
    let F := g9PairSliceEval0945 w P hP
    (∀ i z, F (X i) z = 0) → (∀ i z, F z (Y i) = 0) →
    (g9OwnerHead1034 σ X).det ≠ 0 → (g9OwnerHead1034 τ Y).det ≠ 0 →
    (∀ j, F (x (o j)) (y (o j)) = 0) →
    (∀ e, if rev e then F (x (o (k e))) (y (o (l e))) = 0
                   else F (x (o (l e))) (y (o (k e))) = 0) →
    F (x α) (y α) = 0 → F (x β) (y β) = 0 → F z (y α) = 0 → F (x β) (y α) = 0 →
    (((g9NormalizedFamily0945 l k rev).map
      (eval (fun j => eval p (g9ActualBridgePull0453 σ τ tag j))))ᵀ).mulVec
        (fun ij => w ⟨(σ (.inr ij.1),τ (.inr ij.2),P),hP⟩) = 0 := by
  classical
  dsimp only
  intro hl hr hX hY hOrd hEdge h00 h11 hVel hRev
  let x (m : Fin r) (i : Fin a) := p (.inl (.inl (m,i)))
  let y (m : Fin r) (j : Fin b) := p (.inl (.inr (m,j)))
  let z := fun h => p (.inr (.inl h))
  let X := fun i => x (tag (.inl i))
  let Y := fun i => y (tag (.inl i))
  let L := fun (z : Fin a → ℂ) => g9OwnerTail0453 (g9OwnerHead1034 σ X)
    (g9OwnerFoot1034 σ X) (fun i => z (σ (.inl i))) (fun i => z (σ (.inr i)))
  let R := fun (z : Fin b → ℂ) => g9OwnerTail0453 (g9OwnerHead1034 τ Y)
    (g9OwnerFoot1034 τ Y) (fun i => z (τ (.inl i))) (fun i => z (τ (.inr i)))
  let m : Matrix I J ℂ := Matrix.of (fun i j => w ⟨(σ (.inr i),τ (.inr j),P),hP⟩)
  have hzero (x' : Fin a → ℂ) (y' : Fin b → ℂ) (h : g9PairSliceEval0945 w P hP x' y' = 0) :
      (∑ ij : I × J, (L x' ij.1 * R y' ij.2) * m ij.1 ij.2) = 0 := by
    have hh := g9_p_quotient1300 σ τ X Y w hP hl hr hX hY x' y'
    rw [h,mul_zero] at hh
    change dotProduct (L x') (Matrix.mulVec m (R y'))=0 at hh
    rw [←g9_norm_product_eq1034] at hh
    exact hh
  have hraw := g9_p_raw_payload1300 σ τ tag p
  change ∀ q : G9BridgeSlot0453 O I J, _ at hraw
  funext q
  change (∑ ij : I × J,
    ((g9NormalizedFamily0945 l k rev).map (eval (fun j => eval p (g9ActualBridgePull0453 σ τ tag j)))) ij q *
      m ij.1 ij.2) = 0
  simp only [g9_norm_coefficient1034,g9NormX1034,g9NormY1034,g9NormV1034,g9NormW1034]
  rcases q with o|(e|n)
  · simpa only [hraw] using hzero (x (tag (.inr (.inl o)))) (y (tag (.inr (.inl o)))) (hOrd o)
  · cases hb : rev e
    · have he := hEdge e
      simp only [hb,Bool.false_eq_true,if_false] at he ⊢
      simpa only [hraw] using hzero (x (tag (.inr (.inl (l e))))) (y (tag (.inr (.inl (k e))))) he
    · have he := hEdge e
      simp only [hb,if_true] at he ⊢
      simpa only [hraw] using hzero (x (tag (.inr (.inl (k e))))) (y (tag (.inr (.inl (l e))))) he
  · fin_cases n
    · simpa [hraw,x,y] using hzero (x (tag (.inr (.inr 0)))) (y (tag (.inr (.inr 0)))) h00
    · simpa [hraw,x,y] using hzero (x (tag (.inr (.inr 1)))) (y (tag (.inr (.inr 1)))) h11
    · simpa [hraw,x,z] using hzero z (y (tag (.inr (.inr 0)))) hVel
    · simpa [hraw,x,y] using hzero (x (tag (.inr (.inr 1)))) (y (tag (.inr (.inr 0)))) hRev

end
end RectangularH3.ThirdG9
