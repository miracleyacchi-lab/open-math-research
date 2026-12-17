import FourierBlock129
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! Explicit lifting of a batch quotient relation to a relation of its
genuine arms with all radial copies retained. No abstract comparison
planes are introduced. -/
namespace RectangularH3.FortyEight.Mixed.Fourier129
open Submodule
noncomputable section
variable {r a b c : ℕ} {ι : Type*} [DecidableEq ι]

theorem marked_second_zero (z : Raw r a b c) (t : Fin r) :
    secondQuot z t (yAt z t) = 0 := by
  change (allRadials z).mkQ (radial (xAt z t) (yAt z t)) = 0
  apply LinearMap.mem_ker.mp
  rw [ker_mkQ]
  exact subset_span (Set.mem_range_self t)

/-- Drop one actual second coordinate by subtracting the own marked
radial, never by enlarging the all-mark quotient. -/
theorem chart_representative (z : Raw r a b c) (t : Fin r) (d : Fin b)
    (hd : yAt z t d ≠ 0) (v : secondArm z t) :
    ∃ w : Fin b → ℂ, w d = 0 ∧ secondQuot z t w = v.val := by
  obtain ⟨u, hu⟩ := v.property
  refine ⟨u - (u d / yAt z t d) • yAt z t, ?_, ?_⟩
  · change u d - u d / yAt z t d * yAt z t d = 0
    rw [div_mul_cancel₀ _ hd, sub_self]
  · rw [map_sub, map_smul, marked_second_zero, smul_zero, sub_zero]
    exact hu

variable (owner : Fin r → ι) (slice : Fin c → ι)

/-- This is the raw single-batch test: a linear combination of true
pure-second directions is zero modulo all radial rows only when its
complementary velocities vanish. There is one separate radial
coefficient for every slice and every original label. -/
def RawArmTest (z : Raw r a b c) (s : ι) (d : Fin b) : Prop :=
  ∀ (w : Labels owner s → Fin b → ℂ) (ρ : Slices slice s → Fin r → ℂ),
    (∀ t, w t d = 0) →
    (∀ k : Slices slice s,
      (∑ t : Labels owner s,
        z (.inr (t.val,k.val)) • pureSecondMap z t.val (w t)) =
      ∑ i : Fin r, ρ k i • radial (xAt z i) (yAt z i)) →
    ∀ t, w t = 0

/-- The literal raw arm/radial test implies the local code injection
at the *same* pair and third marks. -/
theorem batch_injective_of_raw (z : Raw r a b c) (s : ι) (d : Fin b)
    (hd : ∀ t : Labels owner s, yAt z t.val d ≠ 0)
    (hraw : RawArmTest owner slice z s d) :
    Function.Injective (batchSecond owner slice z s) := by
  classical
  intro u v huv
  let Δ (t : Labels owner s) := u t - v t
  have hΔ (k : Slices slice s) : batchSecond owner slice z s Δ k = 0 := by
    have h := congrFun huv k
    change (∑ t : Labels owner s, z (.inr (t.val,k.val)) • (Δ t).val) = 0
    simp only [Δ,Submodule.coe_sub,smul_sub,Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr h
  have reps (t : Labels owner s) := chart_representative z t.val d (hd t) (Δ t)
  choose w hw₀ hw using reps
  let F (k : Slices slice s) :=
    ∑ t : Labels owner s, z (.inr (t.val,k.val)) • pureSecondMap z t.val (w t)
  have hF (k : Slices slice s) : F k ∈ allRadials z := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change (allRadials z).mkQ (F k) = 0
    unfold F
    simp only [map_sum,map_smul]
    change (∑ t : Labels owner s, z (.inr (t.val,k.val)) • secondQuot z t.val (w t)) = 0
    simpa only [hw,batchSecond] using hΔ k
  have coeff (k : Slices slice s) :
      ∃ ρ : Fin r → ℂ, (∑ i, ρ i • radial (xAt z i) (yAt z i)) = F k :=
    (mem_span_range_iff_exists_fun ℂ).mp (hF k)
  choose ρ hρ using coeff
  have hzero := hraw w ρ hw₀ (fun k => (hρ k).symm)
  funext t
  apply Subtype.ext
  have hz := hw t
  rw [hzero t,map_zero] at hz
  exact sub_eq_zero.mp hz.symm

#print axioms chart_representative
#print axioms batch_injective_of_raw
end
end RectangularH3.FortyEight.Mixed.Fourier129
