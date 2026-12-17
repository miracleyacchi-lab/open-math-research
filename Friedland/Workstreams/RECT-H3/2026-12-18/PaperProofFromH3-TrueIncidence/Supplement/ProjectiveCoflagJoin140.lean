import ProjectiveQuotientContact140

/-! Join actual full and nonfull horizontal contact on one configuration.
The coflag-dimension identity is then the same finite-dimensional
annihilator identity in both cases. -/
namespace RectangularH3.Projective
open Matrix LinearMap Module
noncomputable section

private theorem coflag_dim140 {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (S T B : Submodule K V) (h : T ⊓ S = B) :
    finrank K ((S.dualAnnihilator ⊓ T.dualAnnihilator) : Submodule K (Module.Dual K V)) +
        (finrank K T - finrank K B) = finrank K S.dualAnnihilator := by
  rw [← Submodule.dualAnnihilator_sup_eq]
  have ha := Subspace.finrank_add_finrank_dualAnnihilator_eq (S⊔T)
  have hb := Subspace.finrank_add_finrank_dualAnnihilator_eq S
  have hc := Submodule.finrank_sup_add_finrank_inf_eq S T
  rw [inf_comm,h] at hc
  have hd : finrank K B ≤ finrank K T := Submodule.finrank_mono (h ▸ inf_le_left)
  omega

variable {K I A B C : Type*} [Field K] [Infinite K]
  [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq I] [DecidableEq A] [DecidableEq B] [DecidableEq C]

omit [Infinite K] [DecidableEq A] [DecidableEq B] [DecidableEq C] in
private theorem eval_support_product140
    (f : Matrix ((A × B) × C) Unit K) (w : A × B → K) (e : C → K) :
    tensorEval139 f w e = w ⬝ᵥ ((conormalMatrix139 f) *ᵥ e) := by
  classical
  simp only [tensorEval139,dotProduct,Fintype.sum_prod_type,Matrix.col,Matrix.transpose_apply,
    conormalMatrix139,Matrix.of_apply,Matrix.mulVec,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  ring

/-- All CONTACT_FLAG subspace identities over the actual radial quotient,
with the common marked configuration and explicitly stated open gates.
The dimension equality is written without truncated natural subtraction. -/
theorem actual_projective_coflag_join140
    (x : I → A → K) (y : I → B → K) (z : I → C → K)
    (f : Matrix ((A × B) × C) Unit K)
    (hRank : ∀ (x' : I → A → K) (y' : I → B → K) (z' : I → C → K),
      (actualJacobian139 x' y' z').rank ≤ (actualJacobian139 x y z).rank)
    (hf : actualJacobian139 x y z*f=0)
    (hSupp : ∀ (x' : I → A → K) (y' : I → B → K) (z' : I → C → K)
      (g : Matrix ((A × B) × C) Unit K),
      (actualJacobian139 x' y' z').rank = (actualJacobian139 x y z).rank →
      actualJacobian139 x' y' z' * g = 0 →
      (conormalMatrix139 g).rank ≤ (conormalMatrix139 f).rank)
    (hMark : ∀ i : I, ∀ (x' : I → A → K) (y' : I → B → K) (z' : I → C → K)
      (g : Matrix ((A × B) × C) Unit K),
      (actualJacobian139 x' y' z').rank = (actualJacobian139 x y z).rank →
      actualJacobian139 x' y' z'*g=0 →
      (markerTest140 (x' i) (y' i)*conormalMatrix139 g).rank ≤
      (markerTest140 (x i) (y i)*conormalMatrix139 f).rank)
    (hDim : ¬ (conormalMatrix139 f).rank < Fintype.card C →
      ∀ i : I, 1 < finrank K (LinearMap.ker
        (markerTest140 (x i) (y i)*conormalMatrix139 f).mulVecLin)) :
    let R := actualRadialSpan139 x y
    let T := fun i : I => (LinearMap.range
      (markerTest140 (x i) (y i)).transpose.mulVecLin).map R.mkQ
    let S := (actualPairContactSum139 x y z f).map R.mkQ
    let Pflat := (pairSupportPerp139 f).map R.mkQ
    let Z := S.dualAnnihilator
    let P := Pflat.dualAnnihilator
    let B_i := fun i : I => T i ⊓ Pflat
    P ≤ Z ∧
      ((conormalMatrix139 f).rank < Fintype.card C → P = Z) ∧
      (∀ i : I, T i ⊓ S = B_i i) ∧
      ∀ i : I, finrank K ((Z ⊓ (T i).dualAnnihilator) : Submodule K (Module.Dual K ((A × B → K) ⧸ R))) +
        (finrank K (T i) - finrank K (B_i i)) = finrank K Z := by
  classical
  dsimp only
  let R := actualRadialSpan139 x y
  let T := fun i : I => (LinearMap.range
    (markerTest140 (x i) (y i)).transpose.mulVecLin).map R.mkQ
  let S := (actualPairContactSum139 x y z f).map R.mkQ
  let Pflat := (pairSupportPerp139 f).map R.mkQ
  have hSP : S ≤ Pflat := by
    apply Submodule.map_mono
    apply Submodule.span_le.mpr
    intro p hp
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hp
    obtain ⟨_,_,_,hB,_⟩ := hj
    intro e
    rw [← eval_support_product140]
    exact hB e
  have hn : (conormalMatrix139 f).rank < Fintype.card C → S=Pflat := by
    intro hp
    exact projectivize_contact_span139 _ _ _
      (actual_nonfull_contact_span139 x y z f hf hRank hSupp hp)
  have hST : ∀ i : I, T i ⊓ S = T i ⊓ Pflat := by
    intro i
    by_cases hp : (conormalMatrix139 f).rank < Fintype.card C
    · rw [hn hp]
    · exact actual_projective_contact_horizontal140 x y z f i hRank hf (hMark i) (hDim hp i)
  change Pflat.dualAnnihilator ≤ S.dualAnnihilator ∧
    ((conormalMatrix139 f).rank < Fintype.card C → Pflat.dualAnnihilator = S.dualAnnihilator) ∧
    (∀ i : I, T i ⊓ S = T i ⊓ Pflat) ∧
    ∀ i : I, finrank K ((S.dualAnnihilator ⊓ (T i).dualAnnihilator) : Submodule K (Module.Dual K ((A × B → K) ⧸ R))) +
      (finrank K (T i) - finrank K ((T i ⊓ Pflat) : Submodule K ((A × B → K) ⧸ R))) = finrank K S.dualAnnihilator
  exact ⟨Submodule.dualAnnihilator_anti hSP,fun hp => congrArg Submodule.dualAnnihilator (hn hp).symm,
    hST,fun i => coflag_dim140 S (T i) (T i ⊓ Pflat) (hST i)⟩

#print axioms actual_projective_coflag_join140
end
end RectangularH3.Projective
