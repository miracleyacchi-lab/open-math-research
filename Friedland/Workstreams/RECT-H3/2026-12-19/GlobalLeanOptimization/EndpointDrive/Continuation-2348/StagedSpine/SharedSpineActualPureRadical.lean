import SharedSpineActualProjectedPureContact

open scoped TensorProduct
namespace RectangularH3.SharedSpine.Literal
open Matrix Module

/-- The literal B_i source on the project's zero-pivot velocity chart U_i. -/
def actualRawB {a b c : ℕ} (x : Fin a → ℂ) (y : Fin b → ℂ)
    (T : (Fin c → ℂ) →ₗ[ℂ] Dual ℂ (Pair a b)) (U : Submodule ℂ (Vel a b)) :
    Submodule ℂ U :=
  LinearMap.ker (U.subtype.dualMap.comp (rawThirdEval x y T)).flip

/-- The actual selected-form radical on B_i, written in original velocity
coordinates; no asserted dimension or external J subspace enters. -/
def actualRawJ {a b c : ℕ} (x : Fin a → ℂ) (y : Fin b → ℂ) (z : Fin c → ℂ)
    (T : (Fin c → ℂ) →ₗ[ℂ] Dual ℂ (Pair a b)) (U : Submodule ℂ (Vel a b)) :
    Submodule ℂ U :=
  actualRawB x y T U ⊓ ⨅ η : actualRawB x y T U,
    LinearMap.ker ((hessianForm (T z) η.val.val).comp U.subtype)

theorem mem_actualRawJ {a b c : ℕ} (x : Fin a → ℂ) (y : Fin b → ℂ) (z : Fin c → ℂ)
    (T : (Fin c → ℂ) →ₗ[ℂ] Dual ℂ (Pair a b)) (U : Submodule ℂ (Vel a b))
    (ρ : U) (hρ : (U.subtype.dualMap.comp (rawThirdEval x y T)).flip ρ = 0)
    (h : ∀ η : U, (U.subtype.dualMap.comp (rawThirdEval x y T)).flip η = 0 →
        (T z) (pairD ρ.val.1 η.val.1 ρ.val.2 η.val.2) = 0) :
    ρ ∈ actualRawJ x y z T U := by
  refine ⟨hρ, (Submodule.mem_iInf _).mpr ?_⟩
  intro η
  have hsym : pairD η.val.val.1 ρ.val.1 η.val.val.2 ρ.val.2 =
      pairD ρ.val.1 η.val.val.1 ρ.val.2 η.val.val.2 := by
    funext i j
    simp only [pairD]
    ring
  change (T z) (pairD η.val.val.1 ρ.val.1 η.val.val.2 ρ.val.2) = 0
  rw [hsym]
  exact h η.val η.property

theorem actual_projected_pure_lift_mem_image_rawJ
    {a b c r : ℕ} {p n q : Type*} [Fintype p] [DecidableEq p] [Fintype q]
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (ρ : Fin r → Vel a b) (s : Fin r)
    (U : Submodule ℂ (Vel a b)) (hρ : ρ s ∈ U)
    (N0 : RawIndex a b c → ℂ)
    (er : p ⊕ n ≃ RawArm a b c r) (ec : p ⊕ q ≃ RawIndex a b c)
    (hPivot : ((originalNormalMatrix x y z).submatrix
      (fun i => er (.inl i)) (fun j => ec (.inl j))).det ≠ 0)
    (hN0 : originalNormalMatrix x y z *ᵥ N0 = 0)
    (hMax : ∀ (x' : Fin r → Fin a → ℂ) (y' : Fin r → Fin b → ℂ) (z' : Fin r → Fin c → ℂ),
      (originalNormalMatrix x' y' z').rank ≤ Fintype.card p)
    (hMaxNormal : ∀ (x' : Fin r → Fin a → ℂ) (y' : Fin r → Fin b → ℂ) (z' : Fin r → Fin c → ℂ)
      (N : RawIndex a b c → ℂ),
      (originalNormalMatrix x' y' z').rank = Fintype.card p →
      originalNormalMatrix x' y' z' *ᵥ N = 0 →
      finrank ℂ (LinearMap.range (rawNormal N)) ≤ finrank ℂ (LinearMap.range (rawNormal N0)))
    (e : Fin c → ℂ) (v : Pair a b)
    (he : e ∈ LinearMap.ker (rawNormal N0))
    (hv : ∀ F ∈ LinearMap.range (rawNormal N0), F v = 0)
    (hPure : (∑ i : Fin r, z i ⊗ₜ[ℂ] (radialSpan x y).mkQ
      (pairD (x i) (ρ i).1 (y i) (ρ i).2)) = e ⊗ₜ[ℂ] (radialSpan x y).mkQ v) :
    (radialSpan x y).mkQ (pairD (x s) (ρ s).1 (y s) (ρ s).2) ∈
      (actualRawJ (x s) (y s) (z s) (rawNormal N0) U).map
        (((radialSpan x y).mkQ.comp (pairDLinear (x s) (y s))).comp U.subtype) := by
  obtain ⟨h₁,h₂⟩ := contact_of_actual_projected_pure_lift x y z ρ s U hρ N0 er ec
    hPivot hN0 hMax hMaxNormal e v he hv hPure
  exact ⟨⟨ρ s,hρ⟩, mem_actualRawJ (x s) (y s) (z s) (rawNormal N0) U _ h₁ h₂, rfl⟩

#print axioms actual_projected_pure_lift_mem_image_rawJ
end RectangularH3.SharedSpine.Literal
