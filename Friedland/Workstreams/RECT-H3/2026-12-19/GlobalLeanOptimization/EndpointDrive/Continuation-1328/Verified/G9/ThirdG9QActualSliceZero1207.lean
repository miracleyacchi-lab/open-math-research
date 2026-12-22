import ThirdG9QNormalizedOriginalTests1207

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
noncomputable section

/-- Consume the Q normalized full row rank on the SAME raw point to kill
the original Q conormal slice. The normalizing matrix is not reselected. -/
theorem g9_q_actual_slice_zero1207 {a b r c u : ℕ} {P Q : Fin c}
    {O E I J : Type*} [Fintype I] [Fintype J]
    [Fintype O] [Fintype E]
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
    Function.Surjective ((g9NormalizedFamily0945 l k rev).map
      (eval (fun j => eval p (g9ActualQBridgePull0857 σ τ tag j)))).mulVec →
    ∀ i j, w ⟨(i,j,Q),hQ⟩ = 0 := by
  classical
  dsimp only
  intro hl hr hX hY hOrd hEdge h00 h11 hVel hRev onto
  let M : Matrix (J × I) (G9NormalizedColumns0945 O E) ℂ :=
    (g9NormalizedFamily0945 l k rev).map
      (eval (fun j => eval p (g9ActualQBridgePull0857 σ τ tag j)))
  let m (ij : J × I) := w ⟨(σ (.inr ij.2),τ (.inr ij.1),Q),hQ⟩
  have hK : Mᵀ.mulVec m = 0 :=
    g9_q_normalized_kernel_of_original_tests1207 σ τ tag p l k rev w hQ
      hl hr hX hY hOrd hEdge h00 h11 hVel hRev
  have hm : m = 0 := by
    funext ij
    obtain ⟨v,hv⟩ := onto (Pi.single ij 1)
    change M.mulVec v = Pi.single ij 1 at hv
    have he := Matrix.dotProduct_transpose_mulVec M v m
    rw [hK,hv,dotProduct_zero,dotProduct_single_one] at he
    exact he.symm
  have hF (x : Fin a → ℂ) (y : Fin b → ℂ) :
      g9PairSliceEval0945 w Q hQ x y = 0 := by
    have hh := g9_q_transposed_quotient1207 σ τ
      (fun i j => p (.inl (.inl (tag (.inl i),j))))
      (fun i j => p (.inl (.inr (tag (.inl i),j))))
      w hQ hl hr hX hY x y
    dsimp only at hh
    have hW : Matrix.of (fun (j : J) (i : I) => w ⟨(σ (.inr i),τ (.inr j),Q),hQ⟩) = 0 := by
      ext j i
      exact congrFun hm (j,i)
    rw [hW,Matrix.zero_mulVec,dotProduct_zero] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left (mul_ne_zero hX hY)
  intro i j
  simpa [g9PairSliceEval0945,Pi.single_apply,ite_mul,mul_ite] using
    hF (Pi.single i 1) (Pi.single j 1)

end
end RectangularH3.ThirdG9
