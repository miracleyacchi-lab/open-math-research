import SharedSpineActualAllMarkPrescribed
import SharedSpineActualPairLinearizationExtend
import SharedSpineActualNativeAnnihilator
import SharedSpineActualRawNormalTensor
import SharedSpineActualPureRadical
import SharedSpineActualLocalContactMovement

namespace RectangularH3.SharedSpine.Literal
open Matrix Module LinearMap Polynomial

/-- Prescribe any original label velocity in the selected-form J_i.
All such velocities are realized on the same raw normal incidence,
keeping the full normal stationary to first order. This is the
physical arc needed for common-radical equality, not just a test jet. -/
theorem actual_radical_velocities_stationary_normal_curve
    {a b c r : ℕ} {k n q : Type*} [Fintype k] [DecidableEq k] [Fintype q]
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (pa : Fin r → Fin a) (pb : Fin r → Fin b)
    (hx : ∀ i, x i (pa i) ≠ 0) (hy : ∀ i, y i (pb i) ≠ 0)
    (N₀ : RawIndex a b c → ℂ)
    (er : k ⊕ n ≃ RawArm a b c r) (ec : k ⊕ q ≃ RawIndex a b c)
    (hPivot : ((originalNormalMatrix x y z).submatrix
      (fun i => er (.inl i)) (fun j => ec (.inl j))).det ≠ 0)
    (hN₀ : originalNormalMatrix x y z *ᵥ N₀ = 0)
    (hMax : ∀ (x' : Fin r → Fin a → ℂ) (y' : Fin r → Fin b → ℂ) (z' : Fin r → Fin c → ℂ),
      (originalNormalMatrix x' y' z').rank ≤ Fintype.card k)
    (ρ : ∀ i, rawPairZeroChart (pa i) (pb i))
    (hρ : ∀ i, ρ i ∈ actualRawJ (x i) (y i) (z i) (rawNormal N₀) (rawPairZeroChart (pa i) (pb i))) :
    ∃ (w : Fin r → Fin c → ℂ) (N : RawIndex a b c → ℂ[X]),
        actual_all_mark_normal_pencil x y z (fun i => (ρ i).val) w *ᵥ N = 0 ∧
        (∀ I, (N I).eval 0 = N₀ I) ∧ ∀ I, (N I).coeff 1 = 0 := by
  classical
  let U (i : Fin r) := rawPairZeroChart (pa i) (pb i)
  have hW (i : Fin r) := rawThird_cancel_hessian (x i) (y i) (rawNormal N₀) (U i)
    (rawNormal N₀ (z i)) 0 (ρ i) (by
      intro τ ht
      have h := (Submodule.mem_iInf _).mp (hρ i).2 (⟨τ,ht⟩ : actualRawB (x i) (y i) (rawNormal N₀) (U i))
      have hs := LinearMap.mem_ker.mp h
      have hz : (rawNormal N₀ (z i)) (pairD (ρ i).val.1 τ.val.1 (ρ i).val.2 τ.val.2) = 0 :=
        (actual_hessian_operator_symmetric (rawNormal N₀ (z i)) (ρ i).val τ.val).trans hs
      simpa only [LinearMap.zero_apply,zero_add] using hz)
  choose w hw using hW
  have hZero : rawNormal (0 : RawIndex a b c → ℂ) = 0 := by
    simp [rawNormal]
  have hR (i : Fin r) (u : Fin c → ℂ) :
      rawNormal (0 : RawIndex a b c → ℂ) u (radial (x i) (y i)) +
        rawNormal N₀ u (pairD (x i) (ρ i).val.1 (y i) (ρ i).val.2) = 0 := by
    have hd := DFunLike.congr_fun (LinearMap.mem_ker.mp (hρ i).1) u
    change rawNormal N₀ u (pairD (x i) (ρ i).val.1 (y i) (ρ i).val.2) = 0 at hd
    simp only [hZero,LinearMap.zero_apply,zero_add,hd]
  have hP (i : Fin r) (τ : Vel a b) :
      (rawNormal (0 : RawIndex a b c → ℂ) (z i) + rawNormal N₀ (w i))
        (pairD (x i) τ.1 (y i) τ.2) +
          rawNormal N₀ (z i) (pairD (ρ i).val.1 τ.1 (ρ i).val.2 τ.2) = 0 := by
    simp only [hZero,LinearMap.zero_apply,zero_add]
    have hG := (Submodule.mem_dualAnnihilator _).mp
      (actual_raw_normal_kills_radials x y z N₀ hN₀ (w i)) (radial (x i) (y i))
      (Submodule.subset_span ⟨i,rfl⟩)
    refine actual_pair_linearization_extend_zero_chart (x i) (y i) (pa i) (pb i)
      (hx i) (hy i) (rawNormal N₀ (z i)) (rawNormal N₀ (w i)) (ρ i).val
      (actual_raw_normal_kills_marked_pair x y z N₀ hN₀ i) hG ?_ τ
    intro τ'
    simpa only [LinearMap.zero_apply,zero_add] using hw i τ'
  exact ⟨w,actual_all_mark_normal_prescribed_jet x y z (fun i => (ρ i).val)
    w N₀ 0 er ec hPivot hN₀ hMax hR hP⟩

#print axioms actual_radical_velocities_stationary_normal_curve
end RectangularH3.SharedSpine.Literal
