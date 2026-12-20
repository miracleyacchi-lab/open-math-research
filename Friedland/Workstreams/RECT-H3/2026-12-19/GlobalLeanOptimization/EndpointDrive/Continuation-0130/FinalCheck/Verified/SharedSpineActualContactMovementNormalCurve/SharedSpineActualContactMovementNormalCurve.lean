import SharedSpineActualAllMarkPrescribed
import SharedSpineActualLocalContactMovement
import SharedSpineActualPairLinearizationExtend
import SharedSpineActualNativeAnnihilator
import SharedSpineRawNormalOriginalSurj
import SharedSpineActualOutsideSameM

namespace RectangularH3.SharedSpine.Literal
open Matrix Module LinearMap Polynomial
open scoped TensorProduct

/-- For a Q passing original same-M contact tests, construct all
physical pair and third velocities and the exact original normal
curve with first jet Q∘T. -/
theorem actual_contact_movement_normal_curve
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
    (T : Dual ℂ ((Fin c → ℂ) ⊗[ℂ] (Pair a b ⧸ radialSpan x y)))
    (_hT : ∀ e v, (TensorProduct.curry T) e ((radialSpan x y).mkQ v) = rawNormal N₀ e v) :
    let R := radialSpan x y
    let P := LinearMap.range (TensorProduct.curry T)
    let U (i : Fin r) := rawPairZeroChart (pa i) (pb i)
    ∀ (Q : P →ₗ[ℂ] Dual ℂ (Pair a b))
      (_hQr : ∀ p, Q p ∈ R.dualAnnihilator)
      (_hQ : ∀ i (ρ : U i), ρ ∈ actualRawJ (x i) (y i) (z i) (rawNormal N₀) (U i) →
        Q ((TensorProduct.curry T).rangeRestrict (z i))
          (pairD (x i) ρ.val.1 (y i) ρ.val.2) = 0),
      ∃ (ρ : ∀ i, U i) (w : Fin r → Fin c → ℂ) (N : RawIndex a b c → ℂ[X]),
        (∀ i, ρ i ∈ actualRawB (x i) (y i) (rawNormal N₀) (U i)) ∧
        actual_all_mark_normal_pencil x y z (fun i => (ρ i).val) w *ᵥ N = 0 ∧
        (∀ I, (N I).eval 0 = N₀ I) ∧
        rawNormal (fun I => (N I).coeff 1) = Q.comp (TensorProduct.curry T).rangeRestrict := by
  classical
  let R := radialSpan x y
  let P := LinearMap.range (TensorProduct.curry T)
  let U (i : Fin r) := rawPairZeroChart (pa i) (pb i)
  dsimp only
  intro Q hQr hQ
  let Φ := (TensorProduct.curry T).rangeRestrict
  let F (i : Fin r) := Φ (z i)
  obtain ⟨N₁,hN₁⟩ := rawNormal_surjective_original (Q.comp Φ)
  have hρ (i : Fin r) :=
    actual_local_contact_movement (x i) (y i) (z i) (rawNormal N₀) (U i) (Q (F i)) (hQ i)
  choose ρ w hρ using hρ
  have hR (i : Fin r) (u : Fin c → ℂ) : rawNormal N₁ u (radial (x i) (y i)) +
      rawNormal N₀ u (pairD (x i) (ρ i).val.1 (y i) (ρ i).val.2) = 0 := by
    rw [hN₁]
    have hd := DFunLike.congr_fun (LinearMap.mem_ker.mp (hρ i).1) u
    change rawNormal N₀ u (pairD (x i) (ρ i).val.1 (y i) (ρ i).val.2) = 0 at hd
    rw [hd,add_zero]
    exact (Submodule.mem_dualAnnihilator _).mp (hQr (Φ u)) _ (Submodule.subset_span ⟨i,rfl⟩)
  have hP (i : Fin r) (τ : Vel a b) :
      (rawNormal N₁ (z i) + rawNormal N₀ (w i)) (pairD (x i) τ.1 (y i) τ.2) +
        rawNormal N₀ (z i) (pairD (ρ i).val.1 τ.1 (ρ i).val.2 τ.2) = 0 := by
    rw [hN₁]
    let G := Q (F i) + rawNormal N₀ (w i)
    have hG : G (radial (x i) (y i)) = 0 := by
      unfold G
      rw [LinearMap.add_apply]
      have hr : radial (x i) (y i) ∈ R := Submodule.subset_span ⟨i,rfl⟩
      rw [(Submodule.mem_dualAnnihilator _).mp (hQr (F i)) _ hr,
        (Submodule.mem_dualAnnihilator _).mp
          (actual_raw_normal_kills_radials x y z N₀ hN₀ (w i)) _ hr,add_zero]
    refine actual_pair_linearization_extend_zero_chart (x i) (y i) (pa i) (pb i)
      (hx i) (hy i) (rawNormal N₀ (z i)) G (ρ i).val
      (actual_raw_normal_kills_marked_pair x y z N₀ hN₀ i) hG ?_ τ
    intro τ'
    have hp := (hρ i).2 τ'
    unfold G
    rw [LinearMap.add_apply]
    simpa only [add_assoc, add_left_comm, add_comm] using hp
  obtain ⟨N,hN,hEval,hCoeff⟩ := actual_all_mark_normal_prescribed_jet x y z
    (fun i => (ρ i).val) w N₀ N₁ er ec hPivot hN₀ hMax hR hP
  refine ⟨ρ,w,N,fun i => (hρ i).1,hN,hEval,?_⟩
  rw [funext hCoeff,hN₁]

#print axioms actual_contact_movement_normal_curve
end RectangularH3.SharedSpine.Literal
