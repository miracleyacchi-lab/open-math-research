import ProjectiveSelectedRecordCoflag141
import ProjectiveRadialUpper141

/-! Endpoint for the actual projective CONTACT_FLAG stage on a chosen
record open. The only geometric existence inputs are explicit individual
low-rank-test witnesses, not a preselected joint contact flag. -/
namespace RectangularH3.Projective
open Matrix LinearMap Module
noncomputable section
variable {K I A B C : Type*} [Field K] [Infinite K]
  [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq I] [DecidableEq A] [DecidableEq B] [DecidableEq C]

theorem actual_coflag_on_witnessed_record_open141
    (d : ℕ) (hRank : ∀ s : MarkedState141 K I A B C, s.jac.rank≤d)
    (hLong : Fintype.card A+Fintype.card B < Fintype.card C+2)
    (Ptest : MarkedState141 K I A B C → Prop) (hPtest : PolyOpenTest141 Ptest)
    (b : MarkedState141 K I A B C) (hb : b.good d) (hPb : Ptest b)
    (hRad : ∃ s : MarkedState141 K I A B C, s.good d ∧
      Fintype.card I≤(radialReadout141 s).rank)
    (hStack : ∃ i : I, ∃ s : MarkedState141 K I A B C, s.good d ∧
      d+Fintype.card I+1≤(actualStackMatrix141 s i).rank) :
    ∃ a : MarkedState141 K I A B C, a.good d ∧ Ptest a ∧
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
  classical
  obtain ⟨a,ha,hPa,hRadA,hBoth,hSupp,hMark⟩ := actual_common_record_contact_rank_gates141
    d (Fintype.card I) 0 hRank Ptest hPtest b hb hPb hRad
    (fun i => by
      obtain ⟨s,hs,hRs⟩ := hRad
      refine ⟨s,hs,?_⟩
      have hAug := augmentedPair_projective_dim141 s i
      dsimp only at hAug
      omega) hStack
  refine ⟨a,ha,hPa,?_⟩
  apply coflag_from_selected_record_point141 a d hRank ha (fun i => (hBoth i).2) hSupp hMark
  intro i
  have hT := actual_radial_rank_marker_long141 a hRadA i
  omega

#print axioms actual_coflag_on_witnessed_record_open141
end
end RectangularH3.Projective
