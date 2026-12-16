import FortyEightOwnerGeneric
import FortyEightRowMinor
import FortyEightOwnerLabels

/-! Common-coordinate descent of the owner annihilator. The projector
    uses a bilinear Gram matrix, not a Hermitian one. Nonvanishing of the
    Gram determinant is imposed only on the simultaneous base open. -/
namespace RectangularH3.FortyEight
open Module Matrix Set
open scoped Matrix
variable {K E : Type*} [CommRing K] [Field E] [Algebra K E] {p a : ℕ}

theorem projected_owner_span27 (A : Matrix (Fin p) (Fin a) E)
    (hd : (A * Aᵀ).det ≠ 0) :
    ownerPlane A = Submodule.span E (range fun j => asForm (ownerProjector A j)) := by
  let W := Submodule.span E (range fun j => asForm (ownerProjector A j))
  apply le_antisymm
  · have h : W.dualCoannihilator ≤ Submodule.span E (range A.row) := by
      intro v hv
      have hzero : ownerProjector A *ᵥ v = 0 := by
        funext j
        exact (Submodule.mem_dualCoannihilator _).mp hv _
          (Submodule.subset_span (mem_range_self j))
      rw [ownerProjector,sub_mulVec,smul_mulVec,one_mulVec,sub_eq_zero,Matrix.mul_assoc,
        ← mulVec_mulVec] at hzero
      have he : (A * Aᵀ).det • v ∈ LinearMap.range Aᵀ.mulVecLin :=
        ⟨_,hzero.symm⟩
      rw [Matrix.range_mulVecLin] at he
      have h' := (Submodule.span E (range A.row)).smul_mem (A*Aᵀ).det⁻¹ he
      rwa [inv_smul_smul₀ hd] at h'
    have ht := Submodule.dualAnnihilator_anti h
    rw [Subspace.dualCoannihilator_dualAnnihilator_eq] at ht
    exact ht
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change asForm (ownerProjector A j) ∈ ownerPlane A
    simpa only [Matrix.one_mul] using owner_member A (1 : Matrix (Fin a) (Fin a) E) j

theorem owner_frame27 (A : Matrix (Fin p) (Fin a) K)
    (hd : (A.map (algebraMap K E) * (A.map (algebraMap K E))ᵀ).det ≠ 0) :
    let P := ownerPlane (A.map (algebraMap K E))
    ∃ f : Fin (finrank E P) → Fin a → K,
      LinearIndependent E (fun j => asForm (algebraMap K E ∘ f j)) ∧
      P = Submodule.span E (range fun j => asForm (algebraMap K E ∘ f j)) := by
  let P := ownerPlane (A.map (algebraMap K E))
  let g := fun j => asForm (algebraMap K E ∘ ownerProjector A j)
  have hs : P = Submodule.span E (range g) := by
    rw [show P = _ from projected_owner_span27 _ hd,← projector_map]
    rfl
  obtain ⟨t,ht⟩ := get_independent (K := E) g (show finrank E P ≤ _ from
    le_of_eq (congrArg (fun S : Submodule E (Dual E (Fin a → E)) => finrank E S) hs))
  refine ⟨fun j => ownerProjector A (t j),ht,?_⟩
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · refine le_trans ?_ hs.ge
    exact Submodule.span_mono (range_comp_subset_range t g)
  · change finrank E (Submodule.span E (range (g ∘ t))) = finrank E P
    rw [finrank_span_eq_card ht,Fintype.card_fin]

#print axioms projected_owner_span27
#print axioms owner_frame27
end RectangularH3.FortyEight

/-! All genuine owner matrices can be put simultaneously in nondegenerate
    bilinear projection charts. Coefficients remain polynomials in the actual
    marked coordinates; there is no choice of an unrelated auxiliary plane. -/
namespace RectangularH3.FortyEight
open Matrix MvPolynomial Module
open scoped Matrix
variable {a b r : ℕ} (K : Type*) [Field K]

theorem owner_open27 (p : Fin b → ℕ) (hp : ∀ i, p i ≤ a) (e : OwnerLabels p ↪ Fin r) :
    Contact.Generic (fun x : Fin r × Fin a → K => ∀ i,
      let A := actualOwners p e x i
      (A * Aᵀ).det ≠ 0 ∧ finrank K (ownerPlane A) = a-p i) := by
  classical
  let U (i : Fin b) : Fin (p i) ↪ Fin a := Fin.castLEEmb (hp i)
  obtain ⟨u,hu⟩ := owners_free p e (fun i => unitRows K (U i))
  apply Contact.generic_forall
  intro i
  let A : Matrix (Fin (p i)) (Fin a) (MvPolynomial (Fin r × Fin a) K) := actualOwners p e X i
  have hmap (x : Fin r × Fin a → K) : (A.map (eval x)) = actualOwners p e x i := by
    ext j k
    simp [A,actualOwners]
  let f := (A * Aᵀ).det
  have he (x : Fin r × Fin a → K) : eval x f = (A.map (eval x) * (A.map (eval x))ᵀ).det := by
    unfold f
    rw [RingHom.map_det,RingHom.mapMatrix_apply,Matrix.map_mul]
    rfl
  have hf : f ≠ 0 := by
    intro hz
    have h₀ := he u
    rw [hz,map_zero,show A.map (eval u) = unitRows K (U i) from hu i,unitRows_gram,det_one] at h₀
    exact zero_ne_one h₀
  refine ⟨f,hf,?_⟩
  intro x hx
  rw [he,hmap] at hx
  refine ⟨hx,owner_rank_of_surj _ ?_⟩
  let B := actualOwners p e x i
  apply Matrix.mulVec_surjective_iff_exists_right_inverse.mpr
  refine ⟨Bᵀ * (B * Bᵀ)⁻¹,?_⟩
  rw [← Matrix.mul_assoc]
  exact
    Matrix.mul_nonsing_inv (B*Bᵀ) (isUnit_iff_ne_zero.mpr hx)

#print axioms owner_open27
end RectangularH3.FortyEight
