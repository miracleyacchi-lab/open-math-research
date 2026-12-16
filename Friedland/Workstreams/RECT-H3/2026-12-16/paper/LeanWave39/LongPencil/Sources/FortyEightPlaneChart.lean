import FortyEightRowMinor

/-! Bounded pivot charts for arbitrary subspaces, including the zero
space. Quotient coordinates on a fixed chart are polynomial. -/
namespace RectangularH3.FortyEight
open Module Matrix
noncomputable section
variable {I : Type*} {d : ℕ}

def chartProjection (t : Fin d ↪ I) (Y : I → Fin d → ℂ) :
    (I → ℂ) →ₗ[ℂ] (I → ℂ) :=
  LinearMap.id - (Matrix.of Y).mulVecLin.comp
    (LinearMap.pi fun k => LinearMap.proj (t k))

theorem chart_apply (t : Fin d ↪ I) (Y : I → Fin d → ℂ) (v : I → ℂ) (i : I) :
    chartProjection t Y v i = v i - ∑ k, Y i k * v (t k) := rfl

theorem chart_injective (t : Fin d ↪ I) (Y : Matrix I (Fin d) ℂ)
    (ht : Y.submatrix t id = 1) :
    Function.Injective Y.mulVecLin := by
  have hi := Matrix.mulVec_injective_iff_isUnit.mpr (show IsUnit (Y.submatrix t id) by
    rw [ht]
    exact isUnit_one)
  exact fun _ _ he => hi (funext fun i => congrFun he (t i))

theorem chart_kernel (t : Fin d ↪ I) (Y : I → Fin d → ℂ)
    (ht : (Matrix.of Y).submatrix t id = 1) :
    LinearMap.ker (chartProjection t Y) = LinearMap.range (Matrix.of Y).mulVecLin := by
  ext v
  rw [LinearMap.mem_ker]
  change v - (Matrix.of Y).mulVecLin (fun k => v (t k)) = 0 ↔ _
  rw [sub_eq_zero]
  constructor
  · intro he
    exact ⟨_,he.symm⟩
  · rintro ⟨u,rfl⟩
    have h : (fun k => (Matrix.of Y).mulVecLin u (t k)) = u := by
      change ((Matrix.of Y).submatrix t id) *ᵥ u = u
      rw [ht,one_mulVec]
    rw [h]

theorem chart_dimension (t : Fin d ↪ I) (Y : I → Fin d → ℂ)
    (ht : (Matrix.of Y).submatrix t id = 1) :
    finrank ℂ (LinearMap.ker (chartProjection t Y)) = d := by
  rw [chart_kernel t Y ht, LinearMap.finrank_range_of_inj (chart_injective t _ ht),
    finrank_pi,Fintype.card_fin]

theorem plane_chart [Fintype I] (S : Submodule ℂ (I → ℂ)) (hd : finrank ℂ S = d) :
    ∃ (t : Fin d ↪ I) (Y : I → Fin d → ℂ), (Matrix.of Y).submatrix t id = 1 ∧
      (∀ i j, Complex.normSq (Y i j) ≤ 1) ∧ LinearMap.ker (chartProjection t Y) = S := by
  classical
  let v := Module.finBasisOfFinrankEq ℂ S hd
  let A : Matrix I (Fin d) ℂ := Matrix.of fun i j => (v j).val i
  have hi : LinearIndependent ℂ A.col := v.linearIndependent.map' S.subtype
    (LinearMap.ker_eq_bot.mpr S.subtype_injective)
  obtain ⟨t₀,ht₀⟩ := nonzero_row_minor A hi
  obtain ⟨t,_,ht⟩ := Finset.exists_max_image Finset.univ
    (fun t : Fin d ↪ I => Complex.normSq (A.submatrix t id).det)
    ⟨t₀,Finset.mem_univ _⟩
  have hn := Complex.normSq_pos.mp
    ((Complex.normSq_pos.mpr ht₀).trans_le (ht t₀ (Finset.mem_univ _)))
  obtain ⟨R,he,hb,_⟩ := bounded_chart A t hn (fun u => ht u (Finset.mem_univ _))
  refine ⟨t,A * R,he,hb,Submodule.eq_of_le_of_finrank_eq ?_
    ((chart_dimension _ _ he).trans hd.symm)⟩
  apply le_trans (chart_kernel t (A * R) he).le
  change LinearMap.range (A * R).mulVecLin ≤ S
  rw [Matrix.mulVecLin_mul]
  apply le_trans (LinearMap.range_comp_le_range _ _)
  rw [Matrix.range_mulVecLin]
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact (v j).property

#print axioms chart_injective
#print axioms chart_kernel
#print axioms chart_dimension
#print axioms plane_chart
end
end RectangularH3.FortyEight
