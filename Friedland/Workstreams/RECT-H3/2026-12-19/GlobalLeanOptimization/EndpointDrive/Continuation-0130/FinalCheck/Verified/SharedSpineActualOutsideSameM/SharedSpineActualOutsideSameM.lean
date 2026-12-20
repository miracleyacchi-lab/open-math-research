import SharedSpineContactAnnihilatorOriginalLift
import SharedSpineActualSupportSingular

open scoped TensorProduct
namespace RectangularH3.SharedSpine.Literal
open Module LinearMap

/-- A selected label's genuine singular support form is its native P
member tested on the same physical 0-coordinate chart. -/
def actual_singular_support_at {a b c r : ℕ}
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (T : Dual ℂ ((Fin c → ℂ) ⊗[ℂ] (Pair a b ⧸ radialSpan x y)))
    (i : Fin r) (U : Submodule ℂ (Vel a b)) :
    Submodule ℂ (LinearMap.range (TensorProduct.curry T)) :=
  LinearMap.ker
    ((((radialSpan x y).mkQ.comp (pairDLinear (x i) (y i))).comp U.subtype).dualMap.comp
      (LinearMap.range (TensorProduct.curry T)).subtype)

/-- Transfer the exact physical support-member jet to the same M of
LIFTS. The two unclosed geometry obligations are explicit: a common
radical on the actual P_i, and the same original moving support member
jet for the particular perturbing lift Q passing the contact tests. -/
theorem actual_outside_contact_mem_same_M
    {a b c r : ℕ}
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (N0 : RawIndex a b c → ℂ)
    (T : Dual ℂ ((Fin c → ℂ) ⊗[ℂ] (Pair a b ⧸ radialSpan x y)))
    (hT : ∀ e v, (TensorProduct.curry T) e ((radialSpan x y).mkQ v) = rawNormal N0 e v)
    (U : Fin r → Submodule ℂ (Vel a b)) :
    let R := radialSpan x y
    let P := LinearMap.range (TensorProduct.curry T)
    let S := P.dualCoannihilator
    let F := fun i => (TensorProduct.curry T).rangeRestrict (z i)
    let D := fun i => (R.mkQ.comp (pairDLinear (x i) (y i))).comp (U i).subtype
    ∀ (J : Fin r → Submodule ℂ S)
      (_hJ : ∀ i, (J i).map S.subtype =
        (actualRawJ (x i) (y i) (z i) (rawNormal N0) (U i)).map (D i))
      (_hCommon : ∀ (i : Fin r) (p : P), p ∈ actual_singular_support_at x y T i (U i) →
        ∀ (ρ : U i), ρ ∈ actualRawJ (x i) (y i) (z i) (rawNormal N0) (U i) →
        ∀ (η : U i), η ∈ actualRawB (x i) (y i) (rawNormal N0) (U i) →
          p.val (R.mkQ (pairD η.val.1 ρ.val.1 η.val.2 ρ.val.2)) = 0)
      (_hArc : ∀ Q : P →ₗ[ℂ] Dual ℂ (Pair a b),
        (∀ p, Q p ∈ R.dualAnnihilator) →
        (∀ (i : Fin r) (v : J i) (u : Pair a b), R.mkQ u = ((v : S) : Pair a b ⧸ R) →
          Q (F i) u = 0) →
        ∀ (i : Fin r) (p : P), p ∈ actual_singular_support_at x y T i (U i) →
        ∃ (η : U i) (g : Fin c → ℂ),
          η ∈ actualRawB (x i) (y i) (rawNormal N0) (U i) ∧
          ∀ ρ : U i,
            (formJet (p.val.comp R.mkQ) (Q p + rawNormal N0 g)
              (pairDerivativeJet (x i) (y i) η.val ρ.val)).snd = 0),
      ∀ (i : Fin r) (p : P) (v : S),
        p ∈ actual_singular_support_at x y T i (U i) → v ∈ J i →
        p ⊗ₜ[ℂ] v ∈ LinearMap.range (selectedTerm F J) := by
  classical
  let R := radialSpan x y
  let P := LinearMap.range (TensorProduct.curry T)
  let S := P.dualCoannihilator
  let F (i : Fin r) := (TensorProduct.curry T).rangeRestrict (z i)
  let D (i : Fin r) := (R.mkQ.comp (pairDLinear (x i) (y i))).comp (U i).subtype
  dsimp only
  intro J hJ hCommon hArc i p v hp hv
  by_contra hnot
  obtain ⟨φ,hφ,hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
    (R := ℂ) (M := P ⊗[ℂ] S) (p := LinearMap.range (selectedTerm F J)) hnot inferInstance
  have hAnn : φ ∈ (LinearMap.range (selectedTerm F J)).dualAnnihilator := by
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro u hu
    have hm := Submodule.mem_map_of_mem (f := φ) hu
    rwa [hmap,Submodule.mem_bot] at hm
  obtain ⟨Q,hQr,hQread,hQ⟩ := actual_contact_annihilator_original_lift x y z T J φ hAnn
  obtain ⟨η,g,hη,hmov⟩ := hArc Q hQr hQ i p hp
  have hv' : (v : Pair a b ⧸ R) ∈ (actualRawJ (x i) (y i) (z i) (rawNormal N0) (U i)).map (D i) := by
    rw [← hJ i]
    exact ⟨v,hv,rfl⟩
  obtain ⟨ρ,hρ,hvρ⟩ := hv'
  change R.mkQ (pairD (x i) ρ.val.1 (y i) ρ.val.2) = (v : Pair a b ⧸ R) at hvρ
  have hjet := hmov ρ
  rw [formJet_pairDerivative_snd] at hjet
  have hC := hCommon i p hp ρ hρ η hη
  have hg0 : rawNormal N0 g (pairD (x i) ρ.val.1 (y i) ρ.val.2) = 0 := by
    rw [← hT, hvρ]
    exact (Submodule.mem_dualCoannihilator _).mp v.property _ ⟨g,rfl⟩
  change p.val (R.mkQ (pairD η.val.1 ρ.val.1 η.val.2 ρ.val.2)) +
      (Q p (pairD (x i) ρ.val.1 (y i) ρ.val.2) + rawNormal N0 g
        (pairD (x i) ρ.val.1 (y i) ρ.val.2)) = 0 at hjet
  rw [hC,hg0,add_zero,zero_add,hQread p v _ hvρ] at hjet
  exact hφ hjet

#print axioms actual_outside_contact_mem_same_M
end RectangularH3.SharedSpine.Literal
