import ProjectiveFullContactSpan140

/-! Pass the actual raw horizontal contact equality to the paper's exact
quotient by the radial span. The representative argument needs the radial
span to lie on the second side of each intersection, not on the first. -/
namespace RectangularH3.Projective
open Matrix LinearMap Module
noncomputable section

private theorem quotient_map_inf_on_right140 {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] (R T U : Submodule K V) (hRU : R ≤ U) :
    (T ⊓ U).map R.mkQ = T.map R.mkQ ⊓ U.map R.mkQ := by
  apply le_antisymm
  · exact le_inf (Submodule.map_mono inf_le_left) (Submodule.map_mono inf_le_right)
  · rintro v ⟨⟨t,ht,hvt⟩,⟨u,hu,hvu⟩⟩
    have hr : t-u ∈ R := by
      apply (Submodule.Quotient.mk_eq_zero R).mp
      change R.mkQ (t-u)=0
      rw [map_sub,hvt,hvu,sub_self]
    have htu := Submodule.add_mem U (hRU hr) hu
    rw [sub_add_cancel] at htu
    exact ⟨t,⟨ht,htu⟩,hvt⟩

variable {K I A B C : Type*} [Field K] [Infinite K]
  [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq I] [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- Full-support identity (T_i\cap S=B_i) in the literal projective
pair quotient. The same (x,y,z,f) occurs in every space and both maximum
rank guards. -/
theorem actual_projective_contact_horizontal140
    (x : I → A → K) (y : I → B → K) (z : I → C → K)
    (f : Matrix ((A × B) × C) Unit K) (i : I)
    (hRank : ∀ (x' : I → A → K) (y' : I → B → K) (z' : I → C → K),
      (actualJacobian139 x' y' z').rank ≤ (actualJacobian139 x y z).rank)
    (hf : actualJacobian139 x y z*f=0)
    (hMark : ∀ (x' : I → A → K) (y' : I → B → K) (z' : I → C → K)
      (s : Matrix ((A × B) × C) Unit K),
      (actualJacobian139 x' y' z').rank = (actualJacobian139 x y z).rank →
      actualJacobian139 x' y' z'*s=0 →
      (markerTest140 (x' i) (y' i)*conormalMatrix139 s).rank ≤
      (markerTest140 (x i) (y i)*conormalMatrix139 f).rank)
    (hDim : 1 < finrank K (LinearMap.ker
      (markerTest140 (x i) (y i)*conormalMatrix139 f).mulVecLin)) :
    let R := actualRadialSpan139 x y
    let T := (LinearMap.range (markerTest140 (x i) (y i)).transpose.mulVecLin).map R.mkQ
    let S := (actualPairContactSum139 x y z f).map R.mkQ
    let B_i := T ⊓ (pairSupportPerp139 f).map R.mkQ
    T ⊓ S = B_i := by
  classical
  dsimp only
  let R := actualRadialSpan139 x y
  let T := LinearMap.range (markerTest140 (x i) (y i)).transpose.mulVecLin
  let J := actualPairContactSum139 x y z f
  let P := pairSupportPerp139 f
  change T.map R.mkQ ⊓ J.map R.mkQ = T.map R.mkQ ⊓ P.map R.mkQ
  have hR : R ≤ P := by
    apply Submodule.span_le.mpr
    rintro p ⟨j,rfl⟩
    exact literal_radial_annihilates140 x y z f hf j
  have hJ : (J ⊔ R).map R.mkQ = J.map R.mkQ := by
    rw [Submodule.map_sup]
    have hb : R.map R.mkQ = ⊥ := by
      apply bot_unique
      rintro p ⟨w,hw,rfl⟩
      rw [Submodule.mem_bot,← LinearMap.mem_ker,Submodule.ker_mkQ]
      exact hw
    rw [hb,sup_bot_eq]
  rw [← hJ,← quotient_map_inf_on_right140 R T (J⊔R) le_sup_right,
    ← quotient_map_inf_on_right140 R T P hR]
  congr 1
  exact actual_full_contact_horizontal140 x y z f i hRank hf hMark hDim

#print axioms actual_projective_contact_horizontal140
end
end RectangularH3.Projective
