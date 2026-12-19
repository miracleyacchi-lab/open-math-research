import CoreFanLiteralRadialRestore471
import CoreFanMarkedContactSlices472

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap
noncomputable section

theorem literal_pair_projection_eval473 {a b c r : ℕ} (m : Mark293 a b c r)
    (u : Arm293 a b c r → ℂ) (i : Fin r) :
    literalPairProjection465 m u i = (rawRadialSpan313 (literalMarkPack294 m)).mkQ
      (literalPairMatrix362 m i *ᵥ literalPairVelocity465 u i) := by
  apply congrArg (fun w => (rawRadialSpan313 (literalMarkPack294 m)).mkQ
    (literalPairMatrix362 m i *ᵥ w))
  funext p
  cases p <;> rfl

theorem literal_contact_relation473 {a b c r : ℕ} (m : Mark293 a b c r)
    (B : Fin r → Submodule ℂ ((Fin a × Fin b → ℂ) ⧸ rawRadialSpan313 (literalMarkPack294 m)))
    (u : (i : Fin r) → B i)
    (hLift : ∀ i, ∃ η : PairArm300 a b → ℂ,
      (rawRadialSpan313 (literalMarkPack294 m)).mkQ (literalPairMatrix362 m i *ᵥ η)=u i) :
    u ∈ ker (markedContactSum456 m.z B) ↔
      ∃ w ∈ ker (literalJac293 m).transpose.mulVecLin,
        ∀ i, literalPairProjection465 m w i=u i := by
  classical
  let R := rawRadialSpan313 (literalMarkPack294 m)
  rw [marked_contact_slices472]
  constructor
  · intro hu
    choose η hη using hLift
    have hηR (i) : R.mkQ (literalPairMatrix362 m i *ᵥ η i) = (u i : _) := hη i
    have hS (k) : (∑ i, m.z i k • (literalPairMatrix362 m i *ᵥ η i))∈R := by
      rw [← Submodule.ker_mkQ R,mem_ker,map_sum]
      simpa only [map_smul,hηR] using hu k
    obtain ⟨w,hw,he⟩ := literal_radial_restore471 m η hS
    exact ⟨w,hw,fun i => by rw [literal_pair_projection_eval473,he]; exact hη i⟩
  · rintro ⟨w,hw,he⟩ k
    have hS : (∑ i, m.z i k •
        (literalPairMatrix362 m i *ᵥ literalPairVelocity465 w i))∈R := by
      apply Submodule.mem_span_range_iff_exists_fun ℂ |>.mpr
      refine ⟨fun i => -w (i,.inr (.inr k)),?_⟩
      funext p
      have hp := congrFun (mem_ker.mp hw) (p,k)
      change ((literalJac293 m).transpose *ᵥ w) (p,k)=0 at hp
      rw [literalJac_apply293] at hp
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      apply Eq.symm; apply eq_of_sub_eq_zero
      rw [← Finset.sum_sub_distrib,←hp]
      apply Finset.sum_congr rfl
      intro i _
      rw [literal_pair_read362,literalRadial302,literalMarkOf_pack294]
      change (m.z i k *
        (w (i,.inl p.1)*m.y i p.2 + m.x i p.1*w (i,.inr (.inl p.2)))) - (-w (i,.inr (.inr k))) * _ = _
      ring_nf
    have hq : R.mkQ (∑ i, m.z i k • (literalPairMatrix362 m i *ᵥ literalPairVelocity465 w i)) = 0 :=
      mem_ker.mp ((Submodule.ker_mkQ R).symm ▸ hS)
    change (rawRadialSpan313 (literalMarkPack294 m)).mkQ _ = 0 at hq
    simpa only [map_sum,map_smul,← literal_pair_projection_eval473,he] using hq

#print axioms literal_contact_relation473
end
end RectangularH3.FortyEight.SmallWide
