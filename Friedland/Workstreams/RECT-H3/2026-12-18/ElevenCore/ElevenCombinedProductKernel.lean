import ElevenScalarProductLift

namespace RectangularH3.ElevenCore

/-- Product-generated kernel of the combined evaluation. The scalar
corrections are precisely the prescriptions supplied by SECOND §3.2. -/
theorem combined_product_kernel
    {R B S V D : Type*}
    [AddCommGroup V] [Module ℂ V]
    [AddCommGroup D] [Module ℂ D]
    (A : (R → B → ℂ) →ₗ[ℂ] V)
    (C : (R → S → ℂ) →ₗ[ℂ] V)
    (psi : (R → S → ℂ) →ₗ[ℂ] D)
    (hcore : Submodule.span ℂ {u | u ∈ A.ker ∧
      ∃ x : R → ℂ, ∃ y : B → ℂ, u = fun i j => x i * y j} = A.ker)
    (J : Type*) (xj : J → R → ℂ) (yj : J → S → ℂ)
    (hscalar : Submodule.span ℂ (Set.range (fun j => fun i k => xj j i * yj j k)) = psi.ker)
    (hlift : ∀ j : J, ∃ v : B → ℂ,
      A (fun i k => xj j i * v k) = C (fun i k => xj j i * yj j k)) :
    ∀ (u : R → B → ℂ) (w : R → S → ℂ),
      A u + C w = 0 → psi w = 0 →
      (u,w) ∈ Submodule.span ℂ
        {p : (R → B → ℂ) × (R → S → ℂ) |
          A p.1 + C p.2 = 0 ∧ psi p.2 = 0 ∧
          ∃ (x : R → ℂ) (v : B → ℂ) (y : S → ℂ),
            p = (fun i j => x i * v j, fun i j => x i * y j)} := by
  classical
  intro u w hu hw
  let K := Submodule.span ℂ
        {p : (R → B → ℂ) × (R → S → ℂ) |
          A p.1 + C p.2 = 0 ∧ psi p.2 = 0 ∧
          ∃ (x : R → ℂ) (v : B → ℂ) (y : S → ℂ),
            p = (fun i j => x i * v j, fun i j => x i * y j)}
  let inj := LinearMap.inl ℂ (R → B → ℂ) (R → S → ℂ)
  let pr := LinearMap.snd ℂ (R → B → ℂ) (R → S → ℂ)
  have hc : A.ker ≤ K.comap inj := by
    rw [← hcore]
    apply Submodule.span_le.mpr
    rintro z ⟨hz,x,y,rfl⟩
    apply Submodule.subset_span
    refine ⟨?_, by simp, x,y,0,?_⟩
    · simpa using hz
    · ext <;> simp [inj]
  have hs : psi.ker ≤ K.map pr := by
    rw [← hscalar]
    apply Submodule.span_le.mpr
    rintro z ⟨j,rfl⟩
    let x := xj j
    let y := yj j
    have hz : psi (fun i k => x i * y k) = 0 := by
      change (fun i k => x i * y k) ∈ psi.ker
      rw [← hscalar]
      exact Submodule.subset_span (Set.mem_range_self j)
    obtain ⟨v,hv⟩ := hlift j
    refine ⟨(-(fun i j => x i * v j), fun i j => x i * y j), ?_, rfl⟩
    apply Submodule.subset_span
    refine ⟨?_,hz,x,-v,y,?_⟩
    · rw [map_neg,hv,neg_add_cancel]
    · ext <;> simp
  obtain ⟨p,hp,he⟩ := hs (show w ∈ psi.ker from hw)
  have hK : K ≤ (A.coprod C).ker := by
    apply Submodule.span_le.mpr
    intro p hp
    exact hp.1
  have hzero : A p.1 + C p.2 = 0 := hK hp
  change p.2 = w at he
  have hd : u-p.1 ∈ A.ker := by
    change A (u-p.1) = 0
    rw [map_sub, sub_eq_zero]
    exact add_right_cancel (hu.trans (by simpa [he] using hzero.symm))
  have hmem := hc hd
  change (u-p.1,0) ∈ K at hmem
  have hsum := K.add_mem hmem hp
  convert hsum using 1
  ext <;> simp [he]

end RectangularH3.ElevenCore
