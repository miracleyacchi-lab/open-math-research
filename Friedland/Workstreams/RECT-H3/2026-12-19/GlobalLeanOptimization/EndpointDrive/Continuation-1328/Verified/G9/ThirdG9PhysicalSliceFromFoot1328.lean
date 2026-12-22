import ThirdG9PActualQuotient1300

namespace RectangularH3.ThirdG9
open Matrix
noncomputable section

/-- A normalized row-dual zero can be killed without unfolding the
physical charts which occur in its row and column types. -/
theorem g9_normalized_dual_zero1328 {X Y : Type*} [Fintype X] [Fintype Y]
    (M : Matrix X Y ℂ) (w : X → ℂ)
    (hRank : Function.Surjective M.mulVec) (h : Mᵀ.mulVec w=0) : w=0 := by
  classical
  funext i
  obtain ⟨v,hv⟩ := hRank (Pi.single i 1)
  have he := Matrix.dotProduct_transpose_mulVec M v w
  rw [h,hv,dotProduct_zero,dotProduct_single_one] at he
  exact he.symm

/-- Owner annihilation and zero residual coefficients force every original
entry of the actual P functional to vanish. -/
theorem g9_physical_slice_from_foot1328 {a b c u : ℕ} {P Q : Fin c}
    {I J : Type*} [Fintype I] [Fintype J]
    (σ : Fin u ⊕ I ≃ Fin a) (τ : Fin u ⊕ J ≃ Fin b)
    (X : Fin u → Fin a → ℂ) (Y : Fin u → Fin b → ℂ)
    (w : G9PairRow0945 a b c P Q → ℂ) (hP : P ∈ ({P,Q} : Finset (Fin c)))
    (hL : ∀ i z, g9PairSliceEval0945 w P hP (X i) z=0)
    (hR : ∀ i z, g9PairSliceEval0945 w P hP z (Y i)=0)
    (hX : (g9OwnerHead1034 σ X).det≠0) (hY : (g9OwnerHead1034 τ Y).det≠0)
    (hFoot : ∀ i j, w ⟨(σ (.inr i),τ (.inr j),P),hP⟩=0) :
    ∀ i j, w ⟨(i,j,P),hP⟩=0 := by
  classical
  have hF (x : Fin a → ℂ) (y : Fin b → ℂ) : g9PairSliceEval0945 w P hP x y=0 := by
    have hh := g9_p_quotient1300 σ τ X Y w hP hL hR hX hY x y
    dsimp only at hh
    have hW : Matrix.of (fun (i : I) (j : J) => w ⟨(σ (.inr i),τ (.inr j),P),hP⟩) = 0 :=
      Matrix.ext hFoot
    rw [hW,Matrix.zero_mulVec,dotProduct_zero] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left (mul_ne_zero hX hY)
  intro i j
  simpa [g9PairSliceEval0945,Pi.single_apply,ite_mul,mul_ite] using
    hF (Pi.single i 1) (Pi.single j 1)

end
end RectangularH3.ThirdG9
