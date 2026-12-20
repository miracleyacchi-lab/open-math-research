import SharedSpineActualNativeAllPure
import SharedSpineActualNativeAnnihilator
import SharedSpineActualNativeMaximal

open scoped TensorProduct
namespace RectangularH3.SharedSpine.Literal
open Matrix Module LinearMap

/-- All three contact-coefficient hypotheses refer to a single actual
zero-coordinate pair chart, single normal and single radial quotient. -/
theorem actual_contact_inputs_same_zero_chart
    {a b c r : ℕ} {k n q : Type*} [Fintype k] [DecidableEq k] [Fintype q]
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (pa : Fin r → Fin a) (pb : Fin r → Fin b)
    (hx : ∀ i, x i (pa i) ≠ 0) (hy : ∀ i, y i (pb i) ≠ 0)
    (N0 : RawIndex a b c → ℂ)
    (er : k ⊕ n ≃ RawArm a b c r) (ec : k ⊕ q ≃ RawIndex a b c)
    (hPivot : ((originalNormalMatrix x y z).submatrix
      (fun i => er (.inl i)) (fun j => ec (.inl j))).det ≠ 0)
    (hN0 : originalNormalMatrix x y z *ᵥ N0 = 0)
    (hMax : ∀ (x' : Fin r → Fin a → ℂ) (y' : Fin r → Fin b → ℂ) (z' : Fin r → Fin c → ℂ),
      (originalNormalMatrix x' y' z').rank ≤ Fintype.card k)
    (hMaxNormal : ∀ (x' : Fin r → Fin a → ℂ) (y' : Fin r → Fin b → ℂ) (z' : Fin r → Fin c → ℂ)
      (N : RawIndex a b c → ℂ),
      (originalNormalMatrix x' y' z').rank = Fintype.card k →
      originalNormalMatrix x' y' z' *ᵥ N = 0 →
      finrank ℂ (LinearMap.range (rawNormal N)) ≤ finrank ℂ (LinearMap.range (rawNormal N0))) :
    let R := radialSpan x y
    let D (i : Fin r) := (R.mkQ.comp (pairDLinear (x i) (y i))).comp
      (rawPairZeroChart (pa i) (pb i)).subtype
    let V (i : Fin r) := LinearMap.range (D i)
    let A := projectedMovingArm z (fun i => (V i).subtype)
    ∃ T : Dual ℂ ((Fin c → ℂ) ⊗[ℂ] (Pair a b ⧸ R)),
      (∀ e v, (TensorProduct.curry T) e (R.mkQ v) = rawNormal N0 e v) ∧
      T ∈ (LinearMap.range A).dualAnnihilator ∧
      (∀ G ∈ (LinearMap.range A).dualAnnihilator, finrank ℂ (LinearMap.range (TensorProduct.curry G)) ≤
          finrank ℂ (LinearMap.range (TensorProduct.curry T))) ∧
      let S := (LinearMap.range (TensorProduct.curry T)).dualCoannihilator
      ∃ J : Fin r → Submodule ℂ S,
        (∀ i, (J i).map S.subtype =
          (actualRawJ (x i) (y i) (z i) (rawNormal N0) (rawPairZeroChart (pa i) (pb i))).map (D i)) ∧
        (∀ i, (J i).map S.subtype ≤ V i) ∧
        ∀ (e : LinearMap.ker (TensorProduct.curry T)) (v : S) (u : ∀ i, V i),
          A u = (e : Fin c → ℂ) ⊗ₜ[ℂ] (v : Pair a b ⧸ R) →
          ∀ i, (u i).val ∈ (J i).map S.subtype := by
  let U i := rawPairZeroChart (pa i) (pb i)
  obtain ⟨T,hT,J,hJ₁,hJ₂,hJ₃⟩ := actual_native_all_pure_lifts x y z U N0 er ec
    hPivot hN0 hMax hMaxNormal
  have hTAnn := actual_native_curry_annihilates_projected_arms x y z N0 hN0 U T hT
  obtain ⟨T',hT',-,hRank'⟩ := actual_raw_normal_tensor_quotient x y z N0 hN0
  have hEq : TensorProduct.curry T = TensorProduct.curry T' := by
    apply LinearMap.ext
    intro e
    apply LinearMap.ext
    intro v
    obtain ⟨u,rfl⟩ := (radialSpan x y).mkQ_surjective v
    rw [hT,hT']
  have hRank : finrank ℂ (LinearMap.range (TensorProduct.curry T)) =
    finrank ℂ (LinearMap.range (rawNormal N0)) := by rwa [hEq]
  have hr := Matrix.rank_of_det_ne_zero hPivot
  have hle := Matrix.rank_submatrix_le (originalNormalMatrix x y z)
    (fun i => er (.inl i)) (fun i => ec (.inl i))
  have hBaseRank : (originalNormalMatrix x y z).rank = Fintype.card k :=
    le_antisymm (hMax x y z) (hr ▸ hle)
  have hNative := actual_native_maximal_at_same_zero_chart x y z pa pb hx hy N0 T hRank
    (fun N hN => hMaxNormal x y z N hBaseRank hN)
  exact ⟨T,hT,hTAnn,hNative,J,hJ₁,hJ₂,hJ₃⟩

#print axioms actual_contact_inputs_same_zero_chart
end RectangularH3.SharedSpine.Literal
