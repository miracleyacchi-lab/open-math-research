import X2NormalizedQuotient0203

namespace RectangularH3.X2
open LinearMap

variable {K V Top Tail Frame R : Type*} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup Top] [Module K Top]
variable [AddCommGroup Tail] [Module K Tail] [AddCommGroup Frame] [Module K Frame]
variable [AddCommGroup R] [Module K R]

/-- Compare the actual stripe receiver projection to the normalization
of the same bank in the single frozen top split. No column of J changes.
In particular separate local rank witnesses may be put in one chart
without requiring their original quotient matrices to be identical. -/
theorem x2_physical_projection_align2033
    (S : V ≃ₗ[K] Top × Tail) (J : Frame →ₗ[K] V)
    (h : Function.Bijective (frameTop0203 S J))
    (P : V →ₗ[K] R) (hP : Function.Surjective P)
    (hK : P.ker = J.range) :
    ∃ E : Tail ≃ₗ[K] R, E.toLinearMap.comp (actualNormalizedQuot0203 S J h) = P := by
  let Q := actualNormalizedQuot0203 S J h
  let L := S.symm.toLinearMap.comp (LinearMap.inr K Top Tail)
  have hQL (x : Tail) : Q (L x) = x := by
    change normalizedQuot0203 (LinearEquiv.ofBijective (frameTop0203 S J) h)
      (frameTail0203 S J) (S (S.symm (0,x))) = x
    rw [S.apply_symm_apply]
    simp
  have hQK : Q.ker = P.ker := (actual_normalized_quot_ker0203 S J h).trans hK.symm
  let M := P.comp L
  have hPM (x : V) : M (Q x) = P x := by
    have hz : L (Q x) - x ∈ Q.ker := by
      change Q (L (Q x) - x) = 0
      rw [map_sub,hQL,sub_self]
    rw [hQK] at hz
    change P (L (Q x) - x) = 0 at hz
    rw [map_sub] at hz
    exact sub_eq_zero.mp hz
  have hMi : Function.Injective M := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have hz : L x ∈ P.ker := hx
    rw [← hQK] at hz
    change Q (L x) = 0 at hz
    rwa [hQL] at hz
  have hMs : Function.Surjective M := by
    intro y
    obtain ⟨x,hx⟩ := hP y
    exact ⟨Q x,(hPM x).trans hx⟩
  exact ⟨LinearEquiv.ofBijective M ⟨hMi,hMs⟩,LinearMap.ext hPM⟩

#print axioms x2_physical_projection_align2033
end RectangularH3.X2
