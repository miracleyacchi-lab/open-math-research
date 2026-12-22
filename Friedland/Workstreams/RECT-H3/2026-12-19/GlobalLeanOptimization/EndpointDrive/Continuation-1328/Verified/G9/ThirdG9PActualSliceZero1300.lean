import ThirdG9PNormalizedOriginalTests1300
import ThirdG9PhysicalSliceFromFoot1328

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
noncomputable section

/-- Consume the P normalized full row rank on the SAME raw point to kill
the original P conormal slice. The normalizing matrix is not reselected. -/
theorem g9_p_actual_slice_zero1300 {a b r c u : ℕ} {P Q : Fin c}
    {O E I J : Type*} [Fintype I] [Fintype J]
    [Fintype O] [Fintype E]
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
    Function.Surjective ((g9NormalizedFamily0945 l k rev).map
      (eval (fun j => eval p (g9ActualBridgePull0453 σ τ tag j)))).mulVec →
    ∀ i j, w ⟨(i,j,P),hP⟩ = 0 := by
  classical
  dsimp only
  intro hl hr hX hY hOrd hEdge h00 h11 hVel hRev onto
  let M : Matrix (I × J) (G9NormalizedColumns0945 O E) ℂ :=
    (g9NormalizedFamily0945 l k rev).map
      (eval (fun j => eval p (g9ActualBridgePull0453 σ τ tag j)))
  let m (ij : I × J) := w ⟨(σ (.inr ij.1),τ (.inr ij.2),P),hP⟩
  have hK : Mᵀ.mulVec m = 0 :=
    g9_p_normalized_kernel_of_original_tests1300 σ τ tag p l k rev w hP
      hl hr hX hY hOrd hEdge h00 h11 hVel hRev
  have hm : m = 0 := g9_normalized_dual_zero1328 M m onto hK
  exact g9_physical_slice_from_foot1328 σ τ
    (fun i j => p (.inl (.inl (tag (.inl i),j))))
    (fun i j => p (.inl (.inr (tag (.inl i),j))))
    w hP hl hr hX hY (fun i j => congrFun hm (i,j))

end
end RectangularH3.ThirdG9
