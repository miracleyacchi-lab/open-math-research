import CoreFanHigherPinnedParameters571
import CoreFanPhysicalSelectedFrame394
import CoreFanHigherAffineRecordJet621
import CoreFanSelectedRecordJets
import CoreFanSelectedPrivateDenom
import CoreFanActualRealCancellation624
import CoreFanPinnedAffineRaw599
namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 610000 in
theorem actual_614_affine_geometry_inputs_scratch {q d p s r E : ℕ} {κ : Type}
    [Fintype κ] (hm : 0<q) (rows : HigherUpperRows354 q ≃ Fin p)
    (index : Fin (q+2) ≃ HigherMarked365 q) (sel : Fin (q+2) ↪ Fin r)
    (e : Fin r ⊕ Fin E ≃ HigherFirst432 p s × HigherSecond432 (q+2) d)
    (F : FanPrivate344 (HigherMarked365 q) (Fin E) (Fin (d+1)))
    (P : HigherMarked365 q → Matrix (Fin (d+1)) (Fin E) ℂ)
    (hP : ∀ i, P i*F i=1)
    (I : range (fanPrivateProject344 F P) ≃ₗ[ℂ] (κ→ℂ))
    (z : HigherPinnedAmbient571 p s (q+2) d r E → ℂ) :
    let mark := higherMark369 hm rows index
    let σ := HigherPinnedAmbient571 p s (q+2) d r E
    let A (x : σ → ℂ) := (higherAmbientPoly412 (higherLiteralProductPoly416 e)).map
      (eval (higherPin571 mark sel x))
    let M (x : σ → ℂ) := fanQuotientTail348 (A x)⁻¹
    let V (x : σ → ℂ) (i : HigherMarked365 q) : Matrix (Fin E) (Fin (d+1)) ℂ :=
      fun o j => M x o (e.symm (.inl (rows (higherMarkedRow365 i)),.inr j))
    let S (x : σ → ℂ) (i : ScalarGuardIndex199 mark s (Fin E)) :=
      M x i.2 (e.symm ((higherScalarCell432 mark i.1).1,.inl (higherScalarCell432 mark i.1).2))
    ∀ (dj : (σ → ℂ) →L[ℂ] (ScalarGuardIndex199 mark s (Fin E) ⊕ κ → ℂ)),
    HasStrictFDerivAt (fun x => Sum.elim (S x) (I (higherPhysicalGraph431 F (V x) P))) dj z →
    Function.Surjective dj →
    IsUnit (A z).det →
    (∀ i, IsUnit (P i*V z i).det) →
    let z₀ := higherPin571 mark sel z
    let v (v : σ → ℂ) (t : ℂ) := higherPin571 mark sel (z+t • v)
    let V₀ := pinnedPrivateCurve624 mark e (fun _ => z₀) 0
    let F₀ := higherPrivateNormalize579 V₀ (P ∘ index)
    ∃ R : (σ → ℂ) →ₗ[ℂ] (((ReserveNonmark192 mark s × Fin E) → ℂ) × range (fanPrivateProject344 F₀ (P ∘ index))),
      Function.Surjective R ∧
      (∀ u, ∀ᶠ t in 𝓝 (0:ℂ), ∀ i, IsUnit ((P ∘ index) i*(pinnedPrivateCurve624 mark e (v u)) t i).det) ∧
      (∀ u i, HasDerivAt (fun t => pinnedScalarCurve624 mark e (v u) t i) ((R u).1 i) 0) ∧
      (∀ u i o j, HasDerivAt (fun t => (higherPhysicalGraph431 (F ∘ index) ((pinnedPrivateCurve624 mark e (v u)) t) (P ∘ index)).val i o j)
        ((R u).2.val i o j) 0) := by
  classical
  dsimp only
  intro dj hd hDj hA hPdet
  obtain ⟨R,hR,hScal,hPriv⟩ := actual_canonical_pinned_record_jets_scratch hm rows index sel e F P hP I z dj hd hDj hPdet
  refine ⟨R,hR,?_,hScal,hPriv⟩
  intro u
  let mark := higherMark369 hm rows index
  let Z (t : ℂ) := higherPin571 mark sel (z+t • u)
  have hCont : ContinuousAt Z 0 := by
    let v := higherPin571 mark sel u-higherPin571 mark sel 0
    rw [show Z=(fun t : ℂ => higherPin571 mark sel z+t • v) from funext (higher_pin_affine599 mark sel z u)]
    exact (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  obtain ⟨_,hDet⟩ := actual_private_denominator_eventual_scratch hm rows index mark rfl e F P hP I Z hCont
    (by simpa only [Z,zero_smul,add_zero] using hA) (by simpa only [Z,zero_smul,add_zero] using hPdet)
  exact hDet.mono (fun t ht => ht.2)

#print axioms actual_614_affine_geometry_inputs_scratch
end
end RectangularH3.FortyEight.SmallWide
