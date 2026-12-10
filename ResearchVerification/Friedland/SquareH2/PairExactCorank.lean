import ResearchVerification.Friedland.SquareH2.PairLocalCorank

/-! Exact normalized local pair corank in the sufficient external
ambient-minrank regime. Choose a basis of the ACTUAL own conormal
space, prove the radial evaluation matrix represents the literal
equations, and apply rank-nullity. This does not include the
paper's weaker budget cases, its structured higher-minrank
bound, or the outgoing grouped detector. -/

namespace ResearchVerification.Friedland.SquareH2.PairExactCorank

open PairOwnConormal PairLocalMinrank PairLocalCorank MvPolynomial
open scoped BigOperators

variable {I U R : Type} [Fintype I] [Fintype U] [Fintype R]

noncomputable def chosenBasis (t : I → ℂ) :=
  Module.finBasis ℂ (space (U:=U) t)

noncomputable def coeffs (t : I → ℂ) :
    Coefficients (Fin (Module.finrank ℂ (space (U:=U) t))) I U :=
  fun k l i j => (chosenBasis (U:=U) t k).val (l,i,j)

theorem basis_conditions (t : I → ℂ)
    (k : Fin (Module.finrank ℂ (space (U:=U) t))) :
    Conditions t (basisTensor (coeffs (U:=U) t) k) :=
  (chosenBasis (U:=U) t k).property

theorem basis_independent (t : I → ℂ) :
    LinearIndependent ℂ (basisTensor (coeffs (U:=U) t)) := by
  let b := chosenBasis (U:=U) t
  have h : LinearMap.ker (space (U:=U) t).subtype=⊥ :=
    LinearMap.ker_eq_bot.mpr Subtype.val_injective
  exact b.linearIndependent.map' (space (U:=U) t).subtype h

noncomputable def radialMap (t : I → ℂ) (v : Points I U R → ℂ) :
    space (U:=U) t →ₗ[ℂ] (R × Fin 2 → ℂ) :=
  (evaluation (coeffs (U:=U) t) v).mulVecLin.comp
    (chosenBasis (U:=U) t).equivFun.toLinearMap

omit [Fintype R] in
/-- The chosen coordinates do not change the original radial map. -/
theorem radialMap_apply (t : I → ℂ) (v : Points I U R → ℂ)
    (F : space (U:=U) t) (r : R) (l : Fin 2) :
    radialMap t v F (r,l)=
      ∑ i,∑ j,F.val (l,i,j)*v (r,.inl i)*v (r,.inr j) := by
  let b := chosenBasis (U:=U) t
  let f := b.equivFun F
  have h : tensor (coeffs (U:=U) t) f=F.val := by
    have H := congrArg (fun G : space (U:=U) t => G.val) (b.sum_equivFun F)
    have hb (k : Fin (Module.finrank ℂ (space (U:=U) t))) :
        basisTensor (coeffs (U:=U) t) k = (b k).val := by
      funext q
      obtain ⟨l,i,j⟩ := q
      rfl
    simp only [tensor,hb,f] 
    simpa only [Submodule.coe_sum,Submodule.coe_smul] using H
  change (evaluation (coeffs (U:=U) t) v).mulVec f (r,l)=_
  rw [evaluation_apply,h]

omit [Fintype R] in
theorem ker_iff (t : I → ℂ) (v : Points I U R → ℂ) (F : space (U:=U) t) :
    F∈LinearMap.ker (radialMap t v) ↔ Radial v F.val := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h r l
    rw [← radialMap_apply]
    exact congrFun h (r,l)
  · intro h
    funext q
    obtain ⟨r,l⟩ := q
    exact (radialMap_apply t v F r l).trans (h r l)

omit [Fintype R] in
theorem range_eq (t : I → ℂ) (v : Points I U R → ℂ) :
    LinearMap.range (radialMap t v) =
      LinearMap.range (evaluation (coeffs (U:=U) t) v).mulVecLin := by
  ext f
  change (∃ x,radialMap t v x=f) ↔
    ∃ y,(evaluation (coeffs (U:=U) t) v).mulVecLin y=f
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨(chosenBasis (U:=U) t).equivFun x,hx⟩
  · rintro ⟨y,hy⟩
    refine ⟨(chosenBasis (U:=U) t).equivFun.symm y,?_⟩
    change (evaluation (coeffs (U:=U) t) v).mulVecLin
      ((chosenBasis (U:=U) t).equivFun
        ((chosenBasis (U:=U) t).equivFun.symm y))=f
    rwa [LinearEquiv.apply_symm_apply]

/-- Exact kernel dimension [2u^2+2ku+S-2E]_+ on one common
polynomial open. No first-rank-one or low-rank residual is assumed
away; they are excluded by the stated sufficient gates. -/
theorem corank_open (t : I → ℂ) (G : ℕ)
    (hm : 2 ≤ Fintype.card (Axis I U))
    (hamb : Fintype.card (Axis I U)+Fintype.card (Axis I U)-1 ≤ Fintype.card R)
    (hgroup : ∀ g : Option I,Nat.card (PairSupportCardinality.Group t g) ≤ G)
    (hbudget : (Fintype.card U+G)^2-G ≤ Fintype.card R) :
    ∃ Q : MvPolynomial (Points I U R) ℂ,Q ≠ 0 ∧
      ∀ v : Points I U R → ℂ,eval v Q ≠ 0 →
        Module.finrank ℂ (LinearMap.ker (radialMap t v))=
          2*Fintype.card U*Fintype.card U+2*Fintype.card I*Fintype.card U+
            Nat.card (Same t)-2*Fintype.card R := by
  classical
  have hs (g : Option I) :
      Nat.card (PairRankOneExclusion.Support (U:=U) t g) ≤ Fintype.card R := by
    rw [PairSupportCardinality.support_card]
    exact ((PairSupportCardinality.support_size_monotone
      (Fintype.card U)) (hgroup g)).trans hbudget
  obtain ⟨Q,hQ,hgood⟩ := rank_open (R:=R) t (coeffs (U:=U) t)
    (basis_conditions t) (basis_independent t) hm hamb hs
  refine ⟨Q,hQ,?_⟩
  intro v hv
  have hr := hgood v hv
  rw [Fintype.card_fin] at hr
  have hr' : Module.finrank ℂ (LinearMap.range (radialMap t v))=
      min (Module.finrank ℂ (space (U:=U) t)) (2*Fintype.card R) := by
    rw [range_eq]
    exact hr
  have hk := (radialMap t v).finrank_range_add_finrank_ker
  rw [hr'] at hk
  have hd := PairOwnConormal.finrank_eq (U:=U) t
  rw [← hd]
  omega

/-- For an actual grouped schedule, the additional ambient budget
is automatic when r>=4m, both the withheld outgoing count and
the own count are at most m. This covers the corresponding
large-axis regimes; it is not asserted for all small axes. -/
theorem ambient_budget_of_counts (m r B k : ℕ)
    (hr : 4*m ≤ r) (hB : B ≤ m) (hk : k ≤ m) :
    2*m-1 ≤ r-B-k := by omega

#print axioms radialMap_apply
#print axioms ker_iff
#print axioms corank_open
#print axioms ambient_budget_of_counts

end ResearchVerification.Friedland.SquareH2.PairExactCorank
