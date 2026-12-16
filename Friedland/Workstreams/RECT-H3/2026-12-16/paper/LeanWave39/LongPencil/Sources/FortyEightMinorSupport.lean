import FortyEightMinorBalance

/-! Balanced basis witnesses imply the needed support bound even if
the other minors vanish. -/
namespace RectangularH3.FortyEight
open Matrix Module
variable {n N : ℕ} {A : Matrix (Fin N) (Fin n) ℂ}

theorem basis_injective (t : Fin n ↪ Fin N) (h : Complex.normSq (minorDet A t) = 1)
    (u v : Fin n → ℂ) (he : ∀ i, (A *ᵥ u) (t i) = (A *ᵥ v) (t i)) : u = v := by
  have hn : minorDet A t ≠ 0 := by
    intro e
    rw [e,map_zero] at h
    exact zero_ne_one h
  have hi := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det (A.submatrix t id)).mpr (isUnit_iff_ne_zero.mpr hn))
  exact hi (funext he)

theorem maximal_rank (h : MaximalBases A) :
    finrank ℂ (LinearMap.range A.mulVecLin) = n := by
  obtain ⟨t,ht,_⟩ := h.2 ∅
  have hi : Function.Injective A.mulVecLin :=
    fun u v he => basis_injective t ht u v (fun i => congrFun he (t i))
  rw [LinearMap.finrank_range_of_inj hi,finrank_pi,Fintype.card_fin]

theorem maximal_support (h : MaximalBases A)
    (W : Submodule ℂ (Fin N → ℂ)) (hw : W ≤ LinearMap.range A.mulVecLin)
    (S : Finset (Fin N)) (hs : ∀ w ∈ W, ∀ i ∉ S, w i = 0) :
    N * finrank ℂ W ≤ n * S.card := by
  obtain ⟨t,ht,hc⟩ := h.2 S
  let p : W →ₗ[ℂ] (selected S t → ℂ) :=
    { toFun := fun w i => w.val (t i.val)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective p := by
    intro u v he
    obtain ⟨u',hu⟩ := hw u.property
    obtain ⟨v',hv⟩ := hw v.property
    have hres (i : Fin n) : u.val (t i) = v.val (t i) := by
      by_cases hmem : t i ∈ S
      · exact congrFun he ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hmem⟩⟩
      · rw [hs _ u.property _ hmem,hs _ v.property _ hmem]
    rw [← hu, ← hv] at hres
    have hh := basis_injective t ht u' v' hres
    exact Subtype.ext (hu.symm.trans ((congrArg A.mulVecLin hh).trans hv))
  have hd := LinearMap.finrank_le_finrank_of_injective hi
  rw [finrank_pi,Fintype.card_coe] at hd
  exact (Nat.mul_le_mul_left _ hd).trans hc

#print axioms basis_injective
#print axioms maximal_rank
#print axioms maximal_support
end RectangularH3.FortyEight
