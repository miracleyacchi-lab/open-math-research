import PivotSection28

/-! No independent moving-basis assumption is needed to extend a
    prescribed vector at a maximal-rank specialization. -/
namespace RectangularH3.FortyEight
open Module Matrix MvPolynomial
open scoped Matrix
noncomputable section
variable {σ I J : Type*} [Fintype I] [Fintype J]

theorem section_at_max28 (M : Matrix I J (MvPolynomial σ ℂ)) (z : σ → ℂ)
    (hmax : ∀ x : σ → ℂ, Gale.rankC (M.map (eval x)) ≤ Gale.rankC (M.map (eval z)))
    (v : J → ℂ) (hv : (M.map (eval z)).mulVec v = 0) :
    ∃ u : J → MvPolynomial σ ℂ, eval z ∘ u = v ∧
      Contact.Generic (fun x => (M.map (eval x)).mulVec (eval x ∘ u) = 0) := by
  classical
  obtain ⟨P,hP⟩ := compress28 (M.map (eval z))
  let N := P.map (C : ℂ →+* MvPolynomial σ ℂ) * M
  have hN (x : σ → ℂ) : N.map (eval x) = P * M.map (eval x) := by
    have hconst : (P.map (C : ℂ →+* MvPolynomial σ ℂ)).map (eval x) = P := by
      ext i j
      simp [Matrix.map_apply]
    unfold N
    rw [Matrix.map_mul,hconst]
  have hs : Function.Surjective (N.map (eval z)).mulVec := by rw [hN]; exact hP
  have hv' : (N.map (eval z)).mulVec v = 0 := by
    rw [hN,← Matrix.mulVec_mulVec,hv,Matrix.mulVec_zero]
  obtain ⟨u,hu,hg⟩ := onto_section28 N z hs v hv'
  refine ⟨u,hu,(Contact.generic_surjective N ⟨z,hs⟩).mono ?_⟩
  intro x hx
  rw [hN] at hx
  have h := hg x
  rw [hN] at h
  have ht : (eval x ∘ u) ∈ LinearMap.ker (P * M.map (eval x)).mulVecLin :=
    LinearMap.mem_ker.mpr h
  rw [compressed_kernel28 _ _ (hmax x) hx] at ht
  exact LinearMap.mem_ker.mp ht

#print axioms section_at_max28
end
end RectangularH3.FortyEight
