import CoreFanCoflagExact287
import CoreFanQuotientTangent316
import CoreFanContactExtended308

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap Module

/-- Compare the actual physical dual annihilator with the dimension of
the quotient contact flag, not with the dimension of a fresh subspace. -/
theorem fan_actual_flag_width320 {a b c r : ℕ} {σ : Type*}
    (e : Arm293 a b c r → σ)
    (f : Fiber293 a b c → MvPolynomial σ ℂ) (x : σ → ℂ) (i : Fin r) :
    let R := rawRadialSpan313 (x ∘ e)
    let S := extendedContact308 e f x
    let T := rawPairTangent313 (x ∘ e) i
    let E := finrank ℂ ((Fin a × Fin b → ℂ) ⧸ R)
    let H := finrank ℂ (S.map R.mkQ)
    let w := finrank ℂ (range ((S.map R.mkQ).mkQ.comp (T.map R.mkQ).subtype))
    finrank ℂ ((R ⊔ S).dualAnnihilator) + H = E ∧
    finrank ℂ ((R ⊔ S ⊔ T).dualAnnihilator) + w + H = E := by
  dsimp only
  let R := rawRadialSpan313 (x ∘ e)
  let S := extendedContact308 e f x
  let T := rawPairTangent313 (x ∘ e) i
  have hr : R ≤ R ⊔ S := le_sup_left
  have hrt : R ≤ R ⊔ S ⊔ T := hr.trans le_sup_left
  have hmapR : R.map R.mkQ = ⊥ := by simp
  have hd (U : Submodule ℂ (Fin a × Fin b → ℂ)) (hu : R ≤ U) :
      finrank ℂ (U.dualAnnihilator) +
        finrank ℂ (U.map R.mkQ) = finrank ℂ ((Fin a × Fin b → ℂ) ⧸ R) := by
    have hker : ker (R.mkQ.domRestrict U) = R.comap U.subtype := by
      rw [LinearMap.ker_domRestrict, Submodule.ker_mkQ]
    have hk := (R.mkQ.domRestrict U).finrank_range_add_finrank_ker
    rw [hker, (Submodule.comapSubtypeEquivOfLe hu).finrank_eq] at hk
    have hU := Subspace.finrank_add_finrank_dualAnnihilator_eq U
    have hR := R.finrank_quotient_add_finrank
    change finrank ℂ (range (R.mkQ.comp U.subtype)) + finrank ℂ R = finrank ℂ U at hk
    rw [LinearMap.range_comp, Submodule.range_subtype] at hk
    omega
  have hS := hd (R ⊔ S) hr
  rw [Submodule.map_sup,hmapR,bot_sup_eq] at hS
  have hST := hd (R ⊔ S ⊔ T) hrt
  rw [Submodule.map_sup,Submodule.map_sup,hmapR,bot_sup_eq] at hST
  have he := fan_contact_intersection_of_width315 (S.map R.mkQ) (T.map R.mkQ)
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (S.map R.mkQ) (T.map R.mkQ)
  change finrank ℂ (R ⊔ S).dualAnnihilator + finrank ℂ (S.map R.mkQ) = _ ∧ _
  constructor
  · exact hS
  · change finrank ℂ (R ⊔ S ⊔ T).dualAnnihilator +
          finrank ℂ (range ((S.map R.mkQ).mkQ.comp (T.map R.mkQ).subtype)) +
          finrank ℂ (S.map R.mkQ) = finrank ℂ ((Fin a × Fin b → ℂ) ⧸ R)
    omega

theorem fan_actual_flag_intersection_width320 {a b c r : ℕ} {σ : Type*}
    (e : Arm293 a b c r → σ)
    (f : Fiber293 a b c → MvPolynomial σ ℂ) (x : σ → ℂ) (i : Fin r) :
    let R := rawRadialSpan313 (x ∘ e)
    let S := extendedContact308 e f x
    let T := rawPairTangent313 (x ∘ e) i
    let Z := (R ⊔ S).dualAnnihilator
    let K := (R ⊔ T).dualAnnihilator
    let w := finrank ℂ (range ((S.map R.mkQ).mkQ.comp (T.map R.mkQ).subtype))
    finrank ℂ ↥(Z ⊓ K) + w = finrank ℂ Z := by
  dsimp only
  let R := rawRadialSpan313 (x ∘ e)
  let S := extendedContact308 e f x
  let T := rawPairTangent313 (x ∘ e) i
  change finrank ℂ ↥((R ⊔ S).dualAnnihilator ⊓ (R ⊔ T).dualAnnihilator) + _ = _
  have he : (R ⊔ S) ⊔ (R ⊔ T) = R ⊔ S ⊔ T := by
    exact le_antisymm (sup_le le_sup_left (sup_le (le_sup_left.trans le_sup_left) le_sup_right))
      (sup_le le_sup_left (le_sup_right.trans le_sup_right))
  rw [← Submodule.dualAnnihilator_sup_eq,he]
  obtain ⟨h₁,h₂⟩ := fan_actual_flag_width320 e f x i
  change finrank ℂ (R ⊔ S).dualAnnihilator + finrank ℂ (S.map R.mkQ) =
    finrank ℂ ((Fin a × Fin b → ℂ) ⧸ R) at h₁
  change finrank ℂ (R ⊔ S ⊔ T).dualAnnihilator +
    finrank ℂ (range ((S.map R.mkQ).mkQ.comp (T.map R.mkQ).subtype)) +
    finrank ℂ (S.map R.mkQ) = finrank ℂ ((Fin a × Fin b → ℂ) ⧸ R) at h₂
  change finrank ℂ (R ⊔ S ⊔ T).dualAnnihilator +
    finrank ℂ (range ((S.map R.mkQ).mkQ.comp (T.map R.mkQ).subtype)) =
    finrank ℂ (R ⊔ S).dualAnnihilator
  omega

theorem fan_actual_contact_contains_radial320 {a b c r : ℕ} {σ : Type*}
    (e : Arm293 a b c r → σ)
    (f : Fiber293 a b c → MvPolynomial σ ℂ) (x : σ → ℂ) :
    rawRadialSpan313 (x ∘ e) ≤ extendedContact308 e f x := by
  unfold rawRadialSpan313 extendedContact308 actualContactSum302
  exact le_sup_right

theorem fan_actual_flag_readout320 {a b c r : ℕ} {σ : Type*}
    (e : Arm293 a b c r → σ)
    (f : Fiber293 a b c → MvPolynomial σ ℂ) (x : σ → ℂ) (i : Fin r) :
    let R := rawRadialSpan313 (x ∘ e)
    let S := extendedContact308 e f x
    let T := rawPairTangent313 (x ∘ e) i
    let Z := S.dualAnnihilator
    let K := (R ⊔ T).dualAnnihilator
    let w := finrank ℂ (range ((S.map R.mkQ).mkQ.comp (T.map R.mkQ).subtype))
    finrank ℂ ↥(Z ⊓ K) + w = finrank ℂ Z := by
  have h := fan_actual_flag_intersection_width320 e f x i
  dsimp only at h ⊢
  rw [sup_eq_right.mpr (fan_actual_contact_contains_radial320 e f x)] at h
  exact h

#print axioms fan_actual_flag_readout320
#print axioms fan_actual_flag_intersection_width320
#print axioms fan_actual_flag_width320
end RectangularH3.FortyEight.SmallWide
