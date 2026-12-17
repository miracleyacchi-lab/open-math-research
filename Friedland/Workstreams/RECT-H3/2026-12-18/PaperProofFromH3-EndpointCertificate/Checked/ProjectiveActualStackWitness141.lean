import ProjectiveRecordCoflagAssembly141

/-! Derive the single nonradial-stack witness from the genuine H3
defect and ordinary radial/tangent tests on actual marks. -/
namespace RectangularH3.Projective
open Matrix LinearMap Module
noncomputable section
variable {K I A B C : Type*} [Field K] [Infinite K]
  [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq I] [DecidableEq A] [DecidableEq B] [DecidableEq C]

omit [Infinite K] in
theorem actual_stack_witness_from_pair_chart141
    (s : MarkedState141 K I A B C) (d : ℕ) (hs : s.good d)
    (hDef : d+2*Fintype.card I < Fintype.card (I × Arms139 A B C))
    (hRad : Fintype.card I≤(radialReadout141 s).rank)
    (hAug : ∀ i : I, Fintype.card I+Fintype.card A+Fintype.card B ≤
      (augmentedPairMatrix141 s i).rank + 2) :
    ∃ i : I, d+Fintype.card I+1≤(actualStackMatrix141 s i).rank := by
  classical
  have hr := actual_radial_rank_injective141 s hRad
  have hradEq : (radialReadout141 s).rank=Fintype.card I :=
    (Matrix.rank_le_card_width _).antisymm hRad
  have hR (k : I → K) (hk : ∀ p : A × B, (∑ j, s.x j p.1*s.y j p.2*k j)=0) : k=0 := by
    apply hr
    rw [map_zero]
    funext p
    exact hk p
  have hPair (i : I) (ua : A → K) (ub : B → K)
      (hu : pairTangent139 (s.x i) (s.y i) ua ub ∈ actualRadialSpan139 s.x s.y) :
      ∃ α β : K, ua=α • s.x i ∧ ub=β • s.y i := by
    obtain ⟨hx,hy⟩ := actual_radial_rank_nonzero141 s hRad i
    have hU := actual_radial_rank_marker_long141 s hRad i
    have hA := augmentedPair_projective_dim141 s i
    dsimp only at hA
    rw [hradEq] at hA
    have hLower := hAug i
    have hri : (fun p : A × B => s.x i p.1*s.y i p.2) ∈ actualRadialSpan139 s.x s.y :=
      Submodule.subset_span ⟨i,rfl⟩
    exact radial_pair_chart_of_tangent_dim140 _ _ hx hy (actualRadialSpan139 s.x s.y)
      hri (by omega) _ _ hu
  have hsRank : (actualJacobian139 s.x s.y s.z).rank=d := hs.1
  obtain ⟨u,hu,i,hi⟩ := actual_genuine_nonradial_relation140 s.x s.y s.z (by rwa [hsRank]) hR hPair
  have hh := (actual_nonradial_stack_rank140 s.x s.y s.z i).mp ⟨u,hu,hi⟩
  have hRcard : finrank K (actualRadialSpan139 s.x s.y)=Fintype.card I := by
    rw [← radialReadout_rank141,hradEq]
  rw [hsRank,hRcard] at hh
  refine ⟨i,?_⟩
  rw [actualStack_matrix_rank141]
  exact hh

#print axioms actual_stack_witness_from_pair_chart141
end
end RectangularH3.Projective
