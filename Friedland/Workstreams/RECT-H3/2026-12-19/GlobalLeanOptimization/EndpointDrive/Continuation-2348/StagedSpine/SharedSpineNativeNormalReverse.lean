import SharedSpineRawNormalOriginalSurj
import SharedSpineOriginalNormalReverseRows
import SharedSpineActualNativeAnnihilator

open scoped TensorProduct
namespace RectangularH3.SharedSpine.Literal
open Matrix Module LinearMap

/-- The actual zero-coordinate pair chart, with the original (nonzero)
coordinate pivots. -/
def rawPairZeroChart {a b : ℕ} (p : Fin a) (q : Fin b) : Submodule ℂ (Vel a b) :=
  LinearMap.ker ((LinearMap.proj p).comp (LinearMap.fst ℂ (Fin a → ℂ) (Fin b → ℂ))) ⊓
  LinearMap.ker ((LinearMap.proj q).comp (LinearMap.snd ℂ (Fin a → ℂ) (Fin b → ℂ)))

/-- Every native annihilator of the actual projective chart comes from
the original uncompressed raw conormal equations, at exactly this point. -/
theorem actual_native_normal_readback_from_zero_chart {a b c r : ℕ}
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (p : Fin r → Fin a) (q : Fin r → Fin b)
    (hx : ∀ i, x i (p i) ≠ 0) (hy : ∀ i, y i (q i) ≠ 0)
    (T : Dual ℂ ((Fin c → ℂ) ⊗[ℂ] (Pair a b ⧸ radialSpan x y)))
    (hT : T ∈ (LinearMap.range (projectedMovingArm z (fun i =>
      (((radialSpan x y).mkQ.comp (pairDLinear (x i) (y i))).comp
        (rawPairZeroChart (p i) (q i)).subtype)))).dualAnnihilator) :
    ∃ N : RawIndex a b c → ℂ, originalNormalMatrix x y z *ᵥ N = 0 ∧
      (∀ e v, (TensorProduct.curry T) e ((radialSpan x y).mkQ v) = rawNormal N e v) ∧
      finrank ℂ (LinearMap.range (TensorProduct.curry T)) =
        finrank ℂ (LinearMap.range (rawNormal N)) := by
  classical
  let R := radialSpan x y
  let F := R.mkQ.dualMap.comp (TensorProduct.curry T)
  obtain ⟨N,hN⟩ := rawNormal_surjective_original F
  have hR (e : Fin c → ℂ) (v : Pair a b) :
      (TensorProduct.curry T) e (R.mkQ v) = rawNormal N e v := by
    rw [hN]
    rfl
  have hkill (i : Fin r) (ρ : Vel a b) : rawNormal N (z i)
      (pairD (x i) ρ.1 (y i) ρ.2) = 0 := by
    obtain ⟨u,v,hu,hv,hq⟩ := (projected_pair_tangent_iff x y i (p i) (q i) (hx i) (hy i)
      (R.mkQ (pairD (x i) ρ.1 (y i) ρ.2))).mp ⟨ρ.1,ρ.2,rfl⟩
    let U (i : Fin r) := rawPairZeroChart (p i) (q i)
    let D (i : Fin r) := ((R.mkQ.comp (pairDLinear (x i) (y i))).comp (U i).subtype)
    let η : U i := ⟨⟨u,v⟩,hu,hv⟩
    let t : ∀ i, U i := Pi.single i η
    have hM := (Submodule.mem_dualAnnihilator _).mp hT _
      (LinearMap.mem_range_self (projectedMovingArm z D) t)
    rw [projectedMovingArm_apply] at hM
    have hsum : (∑ s, z s ⊗ₜ[ℂ] D s (t s)) = z i ⊗ₜ[ℂ] D i η := by
      rw [Finset.sum_eq_single i]
      · simp [t]
      · intro j _ hji
        simp [t,Pi.single_eq_of_ne hji]
      · simp
    rw [hsum] at hM
    rw [← hR, ← hq]
    exact hM
  have heq : LinearMap.ker (TensorProduct.curry T) = LinearMap.ker (rawNormal N) := by
    ext e
    simp only [LinearMap.mem_ker]
    constructor
    · intro he
      apply LinearMap.ext
      intro v
      simp only [← hR,he,LinearMap.zero_apply]
    · intro he
      apply LinearMap.ext
      intro v
      obtain ⟨v',rfl⟩ := R.mkQ_surjective v
      simp only [hR,he,LinearMap.zero_apply]
  have hdim₁ := LinearMap.finrank_range_add_finrank_ker (TensorProduct.curry T)
  have hdim₂ := LinearMap.finrank_range_add_finrank_ker (rawNormal N)
  rw [heq] at hdim₁
  refine ⟨N,actual_original_normal_rows_of_annihilation x y z N ?_ hkill,hR,
    Nat.add_right_cancel (hdim₁.trans hdim₂.symm)⟩
  intro i t
  rw [← hR]
  have hq : R.mkQ (radial (x i) (y i)) = 0 :=
    (Submodule.Quotient.mk_eq_zero (p := R)).mpr (Submodule.subset_span ⟨i,rfl⟩)
  rw [hq,map_zero]

#print axioms actual_native_normal_readback_from_zero_chart
end RectangularH3.SharedSpine.Literal
