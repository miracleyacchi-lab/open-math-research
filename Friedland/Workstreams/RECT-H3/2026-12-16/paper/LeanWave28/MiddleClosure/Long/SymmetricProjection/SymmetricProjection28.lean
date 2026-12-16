import UniformRelationRank28

/-! Concrete relabelling of a polynomial *relation space*, independent
    of any choice of frame or of the equation coordinates defining it. -/
namespace RectangularH3.FortyEight
open Module MvPolynomial
variable {σ I : Type*} [Fintype I] {N ρ : ℕ}

theorem symmetric_projection28
    (M : Matrix I (Fin N) (MvPolynomial σ ℂ))
    (hsym : ∀ (π : Equiv.Perm (Fin N)) (x : σ → ℂ), ∃ y : σ → ℂ,
       ∀ v ∈ LinearMap.ker (M.map (eval y)).mulVecLin,
         v ∘ π ∈ LinearMap.ker (M.map (eval x)).mulVecLin) :
    Contact.Generic (fun x : σ → ℂ =>
      let U := LinearMap.ker (M.map (eval x)).mulVecLin
      ∀ s t : Fin ρ ↪ Fin N, finrank ℂ (U.map (restrict28 s)) =
        finrank ℂ (U.map (restrict28 t))) := by
  classical
  apply generic_uniform28 M
  intro s t x
  obtain ⟨π,hπ⟩ := Equiv.Perm.exists_extending_pair s t s.injective t.injective
  obtain ⟨y,hy⟩ := hsym π x
  refine ⟨y,?_⟩
  let A := ((stack28 M s).map (eval x)).mulVecLin
  let B := ((stack28 M t).map (eval y)).mulVecLin
  let L : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ) := LinearMap.pi fun i => LinearMap.proj (π i)
  have hi : Function.Injective L := by
    intro v w he
    funext k
    obtain ⟨i,rfl⟩ := π.surjective k
    exact congrFun he i
  have hk : (LinearMap.ker B).map L ≤ LinearMap.ker A := by
    rintro _ ⟨v,hv,rfl⟩
    unfold A
    unfold B at hv
    rw [stack_ker28] at hv ⊢
    refine ⟨hy v hv.1,LinearMap.mem_ker.mpr ?_⟩
    funext i
    change v (π (s i)) = 0
    rw [hπ]
    exact congrFun (LinearMap.mem_ker.mp hv.2) i
  have hb := Submodule.finrank_mono hk
  rw [← (Submodule.equivMapOfInjective L hi (LinearMap.ker B)).finrank_eq] at hb
  have hA := A.finrank_range_add_finrank_ker
  have hB := B.finrank_range_add_finrank_ker
  change finrank ℂ (LinearMap.range A) ≤ finrank ℂ (LinearMap.range B)
  omega

#print axioms symmetric_projection28
end RectangularH3.FortyEight
