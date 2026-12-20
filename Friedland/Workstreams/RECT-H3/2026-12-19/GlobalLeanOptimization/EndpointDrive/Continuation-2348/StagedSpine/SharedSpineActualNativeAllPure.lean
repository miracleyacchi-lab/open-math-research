import SharedSpineActualNativeJ

open scoped TensorProduct
namespace RectangularH3.SharedSpine.Literal
open Matrix Module LinearMap

/-- Supplies the exact native hContact premise (hence both zero-lift
and pure-lift inputs) from the original three-arm point, without a
presumed contact containment or an independently chosen collection J. -/
theorem actual_native_all_pure_lifts
    {a b c r : ℕ} {p n q : Type*} [Fintype p] [DecidableEq p] [Fintype q]
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (U : Fin r → Submodule ℂ (Vel a b))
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
      finrank ℂ (LinearMap.range (rawNormal N)) ≤ finrank ℂ (LinearMap.range (rawNormal N0))) :
    let R := radialSpan x y
    let D (i : Fin r) := (R.mkQ.comp (pairDLinear (x i) (y i))).comp (U i).subtype
    let V (i : Fin r) := LinearMap.range (D i)
    ∃ T : Dual ℂ ((Fin c → ℂ) ⊗[ℂ] (Pair a b ⧸ R)),
      (∀ e v, (TensorProduct.curry T) e (R.mkQ v) = rawNormal N0 e v) ∧
      let S := (LinearMap.range (TensorProduct.curry T)).dualCoannihilator
      ∃ J : Fin r → Submodule ℂ S,
        (∀ i, (J i).map S.subtype =
          (actualRawJ (x i) (y i) (z i) (rawNormal N0) (U i)).map (D i)) ∧
        (∀ i, (J i).map S.subtype ≤ V i) ∧
        ∀ (e : LinearMap.ker (TensorProduct.curry T)) (v : S) (u : ∀ i, V i),
          projectedMovingArm z (fun i => (V i).subtype) u = (e : Fin c → ℂ) ⊗ₜ[ℂ] (v : Pair a b ⧸ R) →
          ∀ i, (u i).val ∈ (J i).map S.subtype := by
  classical
  let R := radialSpan x y
  let D (i : Fin r) := (R.mkQ.comp (pairDLinear (x i) (y i))).comp (U i).subtype
  let V (i : Fin r) := LinearMap.range (D i)
  obtain ⟨T,hT,hker,-⟩ := actual_raw_normal_tensor_quotient x y z N0 hN0
  let S := (LinearMap.range (TensorProduct.curry T)).dualCoannihilator
  have hJ (i : Fin r) := actual_native_contact_J_readback x y z N0 T hT i (U i)
  choose J hJ using hJ
  refine ⟨T,hT,J,fun i => (hJ i).1,fun i => (hJ i).1 ▸ (hJ i).2,?_⟩
  intro e v u h
  have hρ (i : Fin r) := (u i).property
  choose ρ hρ using hρ
  obtain ⟨v₀,hv₀⟩ := R.mkQ_surjective (v : Pair a b ⧸ R)
  have he : (e : Fin c → ℂ) ∈ LinearMap.ker (rawNormal N0) := hker ▸ e.property
  have hv : ∀ F ∈ LinearMap.range (rawNormal N0), F v₀ = 0 := by
    rintro _ ⟨t,rfl⟩
    rw [← hT, hv₀]
    exact (Submodule.mem_dualCoannihilator _).mp v.property _ ⟨t,rfl⟩
  rw [projectedMovingArm_apply] at h
  have hPure : (∑ i : Fin r, z i ⊗ₜ[ℂ] R.mkQ
      (pairD (x i) (ρ i).val.1 (y i) (ρ i).val.2)) = (e : Fin c → ℂ) ⊗ₜ[ℂ] R.mkQ v₀ := by
    rw [hv₀,← h]
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun w : Pair a b ⧸ R => z i ⊗ₜ[ℂ] w)
      (show R.mkQ (pairD (x i) (ρ i).val.1 (y i) (ρ i).val.2) = (u i).val from hρ i)
  intro i
  rw [(hJ i).1, ← hρ i]
  exact actual_projected_pure_lift_mem_image_rawJ x y z (fun j => (ρ j).val) i (U i)
    (ρ i).property N0 er ec hPivot hN0 hMax hMaxNormal e v₀ he hv hPure

#print axioms actual_native_all_pure_lifts
end RectangularH3.SharedSpine.Literal
