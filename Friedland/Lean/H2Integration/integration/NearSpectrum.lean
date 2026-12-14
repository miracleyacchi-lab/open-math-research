import OpenSpectrum

/-! The open mapping calculation gives one neighborhood consisting of
matrices admitting the right change of basis required by the pole chart. -/
namespace ResearchVerification.Friedland.RectH2.Spectral
open Matrix Filter
open scoped Topology Matrix.Norms.Operator
noncomputable section
variable {B : Type} [Fintype B] [DecidableEq B]
set_option maxHeartbeats 1500000

def Good (H : Mat B) : Prop :=
  ∃ (S T : Mat B) (v : B → ℂ), S * H = diagonal v * S ∧ T*S = 1 ∧ ∀ b,v b ≠ 0

theorem near_diagonal (a : B → ℂ) (ha : Function.Injective a) (hn : ∀ b,a b≠0) :
    ∀ᶠ H in 𝓝 (diagonal a), Good H := by
  let p : Space B := (1,a,diagonal a)
  have hu : ∀ᶠ X in 𝓝 p, X.1.det ≠ 0 ∧ ∀ b,X.2.1 b ≠ 0 := by
    have hd : Continuous (fun X : Space B => X.1.det) := continuous_fst.matrix_det
    refine (hd.continuousAt.eventually_ne (by simp [p])).and ?_
    rw [Filter.eventually_all]
    intro b
    have hc : Continuous (fun X : Space B => X.2.1 b) :=
      (continuous_apply b).comp (continuous_fst.comp continuous_snd)
    exact hc.continuousAt.eventually_ne (hn b)
  have hv : ∀ᶠ Y in 𝓝 ((0,diagonal a) : Mat B × Mat B),
      ∃ X : Space B, boundary X = Y ∧ X.1.det ≠ 0 ∧ ∀ b,X.2.1 b ≠ 0 := by
    rw [← boundary_open a ha,Filter.eventually_map]
    filter_upwards [hu] with X h
    exact ⟨X,rfl,h⟩
  have ht : Tendsto (fun H : Mat B => ((0 : Mat B),H)) (𝓝 (diagonal a)) (𝓝 (0,diagonal a)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [ht.eventually hv] with H hH
  obtain ⟨⟨X,v,K⟩,h,hX,hv⟩ := hH
  have hK : K=H := congrArg Prod.snd h
  subst H
  exact ⟨X,X⁻¹,v,sub_eq_zero.mp (congrArg Prod.fst h),
    Matrix.nonsing_inv_mul X (isUnit_iff_ne_zero.mpr hX),hv⟩
#print axioms near_diagonal
end
end ResearchVerification.Friedland.RectH2.Spectral
