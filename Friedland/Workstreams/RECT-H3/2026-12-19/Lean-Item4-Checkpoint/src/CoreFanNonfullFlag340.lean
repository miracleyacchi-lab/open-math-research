import CoreFanContactBorder340
import CoreFanActualFlagWidth320

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap Module
noncomputable section

/-- Under the nonfull contact equality, the genuine support P is the
dual annihilator Z of the literal contact span. -/
theorem fan_actual_support_eq_flag340 {a b c r : ℕ} {σ : Type*}
    (e : Arm293 a b c r → σ)
    (f : Fiber293 a b c → MvPolynomial σ ℂ) (x : σ → ℂ)
    (h : extendedContact308 e f x =
      ker (slices293 (fun i => eval x (f i))).transpose.mulVecLin) :
    range ((dotProductEquiv ℂ (Fin a × Fin b)).toLinearMap.comp
      (slices293 (fun i => eval x (f i))).mulVecLin) =
      (extendedContact308 e f x).dualAnnihilator := by
  rw [h]
  let G := slices293 (fun i => eval x (f i))
  apply le_antisymm
  · rintro q ⟨v,rfl⟩
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro w hw
    change (G *ᵥ v) ⬝ᵥ w = 0
    rw [dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec G v w, dotProduct_comm v]
    rw [show G.transpose *ᵥ w = 0 from LinearMap.mem_ker.mp hw,zero_dotProduct]
  · intro q hq
    let w := (dotProductEquiv ℂ (Fin a × Fin b)).symm q
    have hw : dotProductEquiv ℂ (Fin a × Fin b) w = q :=
      (dotProductEquiv ℂ (Fin a × Fin b)).apply_symm_apply q
    obtain ⟨v,hv⟩ := contact_transpose_range340 G.transpose w (fun z hz => by
      have hh := (Submodule.mem_dualAnnihilator q).mp hq z (LinearMap.mem_ker.mpr hz)
      rwa [← hw] at hh)
    refine ⟨v,?_⟩
    rw [Matrix.transpose_transpose] at hv
    change dotProductEquiv ℂ (Fin a × Fin b) (G *ᵥ v) = q
    rw [hv,hw]


/-- The nonfull-width budget in CONTACT_FLAG, on the actual radial
quotient and without any separate regularity assumption. -/
theorem fan_actual_nonfull_width340 {a b c r : ℕ} {σ : Type*}
    (e : Arm293 a b c r → σ)
    (f : Fiber293 a b c → MvPolynomial σ ℂ) (x : σ → ℂ)
    (h : extendedContact308 e f x =
      ker (slices293 (fun i => eval x (f i))).transpose.mulVecLin) :
    let R := rawRadialSpan313 (x ∘ e)
    let S := extendedContact308 e f x
    (slices293 (fun i => eval x (f i))).rank + finrank ℂ (S.map R.mkQ) =
      finrank ℂ ((Fin a × Fin b → ℂ) ⧸ R) := by
  dsimp only
  let R := rawRadialSpan313 (x ∘ e)
  let S := extendedContact308 e f x
  let G := slices293 (fun i => eval x (f i))
  change G.rank + finrank ℂ (S.map R.mkQ) = finrank ℂ ((Fin a × Fin b → ℂ) ⧸ R)
  have hR : R ≤ S := fan_actual_contact_contains_radial320 e f x
  have hker : ker (R.mkQ.domRestrict S) = R.comap S.subtype := by
    rw [LinearMap.ker_domRestrict, Submodule.ker_mkQ]
  have hk := (R.mkQ.domRestrict S).finrank_range_add_finrank_ker
  rw [hker, (Submodule.comapSubtypeEquivOfLe hR).finrank_eq] at hk
  change finrank ℂ (range (R.mkQ.comp S.subtype)) + finrank ℂ R = finrank ℂ S at hk
  rw [LinearMap.range_comp, Submodule.range_subtype] at hk
  have hn := G.transpose.mulVecLin.finrank_range_add_finrank_ker
  change G.transpose.rank + finrank ℂ (ker G.transpose.mulVecLin) = _ at hn
  rw [Matrix.rank_transpose,← h] at hn
  change G.rank + finrank ℂ S = _ at hn
  have hQ := R.finrank_quotient_add_finrank
  omega

#print axioms fan_actual_nonfull_width340
#print axioms fan_actual_support_eq_flag340
end
end RectangularH3.FortyEight.SmallWide
