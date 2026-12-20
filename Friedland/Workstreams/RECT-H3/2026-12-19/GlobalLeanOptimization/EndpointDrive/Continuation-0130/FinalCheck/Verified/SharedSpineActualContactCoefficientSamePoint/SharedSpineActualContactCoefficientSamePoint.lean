import SharedSpineActualContactSamePointInputs
import SharedSpineActualContactCoefficient

open scoped TensorProduct
namespace RectangularH3.SharedSpine.Literal
open Matrix Module LinearMap

/-- Actual numerical contact charge at the selected original raw point.
No separate pure lift, projected normal, or native maximum is presumed. -/
theorem actual_contact_coefficient_same_zero_chart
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
      finrank ℂ (LinearMap.range (rawNormal N)) ≤ finrank ℂ (LinearMap.range (rawNormal N0)))
    {m L E p H ν σ : ℕ}
    (hPairDim : ∀ i, finrank ℂ (LinearMap.range
      (((radialSpan x y).mkQ.comp (pairDLinear (x i) (y i))).comp
        (rawPairZeroChart (pa i) (pb i)).subtype)) = L)
    (hRadicalDim : ∀ i, finrank ℂ ((actualRawJ (x i) (y i) (z i) (rawNormal N0)
        (rawPairZeroChart (pa i) (pb i))).map
        (((radialSpan x y).mkQ.comp (pairDLinear (x i) (y i))).comp
          (rawPairZeroChart (pa i) (pb i)).subtype)) = m)
    (hE : finrank ℂ (Pair a b ⧸ radialSpan x y) = E)
    (hp : finrank ℂ (LinearMap.range (rawNormal N0)) = p) (hEH : E = p + H)
    (hν : ν + finrank ℂ (LinearMap.range (projectedMovingArm z (fun i =>
      (LinearMap.range (((radialSpan x y).mkQ.comp (pairDLinear (x i) (y i))).comp
        (rawPairZeroChart (pa i) (pb i)).subtype)).subtype))) = c * E)
    (hσ : r * L = c * E + σ) :
    let R := radialSpan x y
    ∃ T : Dual ℂ ((Fin c → ℂ) ⊗[ℂ] (Pair a b ⧸ R)),
      (∀ e v, (TensorProduct.curry T) e (R.mkQ v) = rawNormal N0 e v) ∧
      let S := (LinearMap.range (TensorProduct.curry T)).dualCoannihilator
      ∃ J : Fin r → Submodule ℂ S,
        (∀ i, (J i).map S.subtype =
          (actualRawJ (x i) (y i) (z i) (rawNormal N0) (rawPairZeroChart (pa i) (pb i))).map
            (((R.mkQ.comp (pairDLinear (x i) (y i))).comp
              (rawPairZeroChart (pa i) (pb i)).subtype))) ∧
        r * m = ν + σ + (c - p) * H +
          finrank ℂ (LinearMap.range (selectedTerm
            (fun i => (TensorProduct.curry T).rangeRestrict (z i)) J)) := by
  let U i := rawPairZeroChart (pa i) (pb i)
  let R := radialSpan x y
  let D (i : Fin r) := (R.mkQ.comp (pairDLinear (x i) (y i))).comp (U i).subtype
  let V (i : Fin r) := LinearMap.range (D i)
  obtain ⟨T,hT,hAnn,hMaxT,J,hJread,hJin,hContact⟩ :=
    actual_contact_inputs_same_zero_chart x y z pa pb hx hy N0 er ec hPivot hN0 hMax hMaxNormal
  let S := (LinearMap.range (TensorProduct.curry T)).dualCoannihilator
  have hJdim (i : Fin r) : finrank ℂ (J i) = m := by
    rw [← Submodule.finrank_map_subtype_eq S (J i), hJread i]
    exact hRadicalDim i
  obtain ⟨T',hT',-,hRank'⟩ := actual_raw_normal_tensor_quotient x y z N0 hN0
  have hEq : TensorProduct.curry T = TensorProduct.curry T' := by
    apply LinearMap.ext
    intro e
    apply LinearMap.ext
    intro v
    obtain ⟨u,rfl⟩ := R.mkQ_surjective v
    rw [hT,hT']
  have hp' : finrank ℂ (LinearMap.range (TensorProduct.curry T)) = p := by rw [hEq,hRank', hp]
  have hc : finrank ℂ (Fin c → ℂ) = c := by simp
  exact ⟨T,hT,J,hJread,actual_contact_coefficient_from_pure_lifts z V T hAnn hMaxT J
    hJin hJdim hPairDim hc hE hp' hEH hν hσ hContact⟩

#print axioms actual_contact_coefficient_same_zero_chart
end RectangularH3.SharedSpine.Literal
