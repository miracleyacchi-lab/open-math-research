import ProjectiveActualContactGateJoin141

/-! The common marked record gate feeds the actual contact proof,
without resampling a pair configuration or conormal between choices. -/
namespace RectangularH3.Projective
open Matrix LinearMap Module
noncomputable section
variable {K I A B C : Type*} [Field K] [Infinite K]
  [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq I] [DecidableEq A] [DecidableEq B] [DecidableEq C]

theorem coflag_from_selected_record_point141
    (a : MarkedState141 K I A B C) (d : ℕ)
    (hRank : ∀ s : MarkedState141 K I A B C, s.jac.rank≤d)
    (ha : a.good d)
    (hStack : ∀ i : I, d+Fintype.card I+1 ≤ (actualStackMatrix141 a i).rank)
    (hSupp : ∀ s : MarkedState141 K I A B C, s.good d →
      (conormalMatrix139 s.f).rank ≤ (conormalMatrix139 a.f).rank)
    (hMark : ∀ i : I, ∀ s : MarkedState141 K I A B C, s.good d →
      (markerTest140 (s.x i) (s.y i)*conormalMatrix139 s.f).rank ≤
      (markerTest140 (a.x i) (a.y i)*conormalMatrix139 a.f).rank)
    (hLong : ∀ i : I, finrank K ((LinearMap.range
       (markerTest140 (a.x i) (a.y i)).transpose.mulVecLin).map
       (actualRadialSpan139 a.x a.y).mkQ) < Fintype.card C) :
    let R := actualRadialSpan139 a.x a.y
    let T := fun i : I => (LinearMap.range
      (markerTest140 (a.x i) (a.y i)).transpose.mulVecLin).map R.mkQ
    let S := (actualPairContactSum139 a.x a.y a.z a.f).map R.mkQ
    let Pflat := (pairSupportPerp139 a.f).map R.mkQ
    let Z := S.dualAnnihilator
    let P := Pflat.dualAnnihilator
    let B_i := fun i : I => T i ⊓ Pflat
    P ≤ Z ∧
      ((conormalMatrix139 a.f).rank < Fintype.card C → P = Z) ∧
      (∀ i : I, T i ⊓ S = B_i i) ∧
      ∀ i : I, finrank K ((Z ⊓ (T i).dualAnnihilator) :
        Submodule K (Module.Dual K ((A × B → K) ⧸ R))) +
        (finrank K (T i) - finrank K (B_i i)) = finrank K Z := by
  have hR' (x' : I → A → K) (y' : I → B → K) (z' : I → C → K) :
      (actualJacobian139 x' y' z').rank ≤ (actualJacobian139 a.x a.y a.z).rank := by
    have h := hRank ⟨x',y',z',a.f⟩
    rw [← ha.1] at h
    exact h
  have hg' (x' : I → A → K) (y' : I → B → K) (z' : I → C → K)
      (g : Matrix ((A × B) × C) Unit K)
      (hr : (actualJacobian139 x' y' z').rank = (actualJacobian139 a.x a.y a.z).rank)
      (hg : actualJacobian139 x' y' z'*g=0) :
      (MarkedState141.mk x' y' z' g).good d := ⟨hr.trans ha.1,hg⟩
  have hS' x' y' z' g hr hg := hSupp ⟨x',y',z',g⟩ (hg' x' y' z' g hr hg)
  have hM' i x' y' z' g hr hg := hMark i ⟨x',y',z',g⟩ (hg' x' y' z' g hr hg)
  apply actual_projective_coflag_join140 a.x a.y a.z a.f hR' ha.2 hS' hM'
  intro _ i
  have hs := hStack i
  rw [actualStack_matrix_rank141] at hs
  have hrad : finrank K (actualRadialSpan139 a.x a.y) ≤ Fintype.card I := by
    rw [← radialReadout_rank141]
    exact Matrix.rank_le_card_width _
  have ht : (actualJacobian139 a.x a.y a.z).rank=d := ha.1
  apply stopped_gate_of_actual_stack140 a.x a.y a.z a.f i hR' ha.2 hS' (hLong i)
  dsimp only
  rw [ht]
  exact lt_of_lt_of_le (by omega : d + finrank K (actualRadialSpan139 a.x a.y) <
    d+Fintype.card I+1) hs

#print axioms coflag_from_selected_record_point141
end
end RectangularH3.Projective
