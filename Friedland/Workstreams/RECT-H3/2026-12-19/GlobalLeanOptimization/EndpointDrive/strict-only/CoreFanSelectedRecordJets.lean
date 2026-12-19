import CoreFanHigherPinnedParameters571
import CoreFanPhysicalSelectedFrame394
import CoreFanHigherAffineRecordJet621
namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module
noncomputable section
set_option maxHeartbeats 160000 in
theorem canonical_private_direction_reindex_scratch {H H' O I S D : Type}
    [Fintype O] [DecidableEq O] [Fintype I] [DecidableEq I]
    [AddCommGroup D] [Module ℂ D]
    (e : H' ≃ H) (F : FanPrivate344 H O I) (P : H → Matrix I O ℂ)
    (A : D → ℂ → FanPrivate344 H O I) (A₀ : FanPrivate344 H O I)
    (s : D → ℂ → S → ℂ)
    (J : D →ₗ[ℂ] ((S → ℂ) × range (fanPrivateProject344 (higherPrivateNormalize579 A₀ P) P)))
    (hJ : Function.Surjective J)
    (hS : ∀ v i, HasDerivAt (fun t => s v t i) ((J v).1 i) 0)
    (hA : ∀ v i o j, HasDerivAt (fun t => (higherPhysicalGraph431 F (A v t) P).val i o j)
      ((J v).2.val i o j) 0) :
    let F₀ := higherPrivateNormalize579 (A₀ ∘ e) (P ∘ e)
    ∃ J' : D →ₗ[ℂ] ((S → ℂ) × range (fanPrivateProject344 F₀ (P ∘ e))),
      Function.Surjective J' ∧
      (∀ v i, HasDerivAt (fun t => s v t i) ((J' v).1 i) 0) ∧
      ∀ v i o j, HasDerivAt
        (fun t => (higherPhysicalGraph431 (F ∘ e) (A v t ∘ e) (P ∘ e)).val i o j)
        ((J' v).2.val i o j) 0 := by
  dsimp only
  obtain ⟨E,hE⟩ := physical_private_frame_relabel394 e (higherPrivateNormalize579 A₀ P) P
  let Q := (LinearEquiv.refl ℂ (S → ℂ)).prodCongr E
  let J' := Q.toLinearMap.comp J
  refine ⟨J',Q.surjective.comp hJ,hS,?_⟩
  intro v i o j
  have hv := hA v (e i) o j
  change HasDerivAt (fun t => (higherPhysicalGraph431 F (A v t) P).val (e i) o j)
    ((E (J v).2).val i o j) 0
  rw [hE]
  exact hv

#print axioms canonical_private_direction_reindex_scratch

set_option maxHeartbeats 450000 in
theorem actual_canonical_pinned_record_jets_scratch {m d p s r E : ℕ} {κ : Type}
    [Fintype κ] (hm : 0<m) (rows : HigherUpperRows354 m ≃ Fin p)
    (index : Fin (m+2) ≃ HigherMarked365 m)
    (sel : Fin (m+2) ↪ Fin r)
    (b : Fin r ⊕ Fin E ≃ HigherFirst432 p s × HigherSecond432 (m+2) d)
    (F : FanPrivate344 (HigherMarked365 m) (Fin E) (Fin (d+1)))
    (P : HigherMarked365 m → Matrix (Fin (d+1)) (Fin E) ℂ)
    (hP : ∀ i, P i*F i=1)
    (I : range (fanPrivateProject344 F P) ≃ₗ[ℂ] (κ→ℂ))
    (z : HigherPinnedAmbient571 p s (m+2) d r E → ℂ) :
    let mark := higherMark369 hm rows index
    let σ := HigherPinnedAmbient571 p s (m+2) d r E
    let A (x : σ → ℂ) := (higherAmbientPoly412 (higherLiteralProductPoly416 b)).map
      (MvPolynomial.eval (higherPin571 mark sel x))
    let M (x : σ → ℂ) := fanQuotientTail348 (A x)⁻¹
    let V (x : σ → ℂ) (i : HigherMarked365 m) : Matrix (Fin E) (Fin (d+1)) ℂ :=
      fun q j => M x q (b.symm (.inl (rows (higherMarkedRow365 i)),.inr j))
    let S (x : σ → ℂ) (i : ScalarGuardIndex199 mark s (Fin E)) :=
      M x i.2 (b.symm ((higherScalarCell432 mark i.1).1,.inl (higherScalarCell432 mark i.1).2))
    ∀ (dj : (σ → ℂ) →L[ℂ] (ScalarGuardIndex199 mark s (Fin E) ⊕ κ → ℂ)),
    HasStrictFDerivAt (fun x => Sum.elim (S x) (I (higherPhysicalGraph431 F (V x) P))) dj z →
    Function.Surjective dj →
    (∀ i, IsUnit (P i*V z i).det) →
    let VFin (x : σ → ℂ) (i : Fin (m+2)) : Matrix (Fin E) (Fin (d+1)) ℂ :=
      fun q j => M x q (b.symm (.inl (mark i),.inr j))
    let F₀ := higherPrivateNormalize579 (VFin z) (P ∘ index)
    ∃ J : (σ → ℂ) →ₗ[ℂ] ((ScalarGuardIndex199 mark s (Fin E) → ℂ) ×
      range (fanPrivateProject344 F₀ (P ∘ index))),
      Function.Surjective J ∧
      (∀ v i, HasDerivAt (fun t : ℂ => S (z+t • v) i) ((J v).1 i) 0) ∧
      ∀ v i o j, HasDerivAt (fun t : ℂ =>
        (higherPhysicalGraph431 (F ∘ index) (VFin (z+t • v)) (P ∘ index)).val i o j)
        ((J v).2.val i o j) 0 := by
  classical
  dsimp only
  intro dj hd hOn hBase
  let mark := higherMark369 hm rows index
  let σ := HigherPinnedAmbient571 p s (m+2) d r E
  let M (x : σ → ℂ) := fanQuotientTail348
    ((higherAmbientPoly412 (higherLiteralProductPoly416 b)).map (MvPolynomial.eval (higherPin571 mark sel x)))⁻¹
  let V (x : σ → ℂ) (i : HigherMarked365 m) : Matrix (Fin E) (Fin (d+1)) ℂ :=
    fun q j => M x q (b.symm (.inl (rows (higherMarkedRow365 i)),.inr j))
  let S (x : σ → ℂ) (i : ScalarGuardIndex199 mark s (Fin E)) :=
    M x i.2 (b.symm ((higherScalarCell432 mark i.1).1,.inl (higherScalarCell432 mark i.1).2))
  obtain ⟨J,hJ,hDer⟩ := higher_rebased_affine_record_jet621 F P hP I V S z dj hBase hd hOn
  exact canonical_private_direction_reindex_scratch index F P (fun v t => V (z+t • v))
    (V z) (fun v t => S (z+t • v)) J hJ (fun v => (hDer v).1) (fun v => (hDer v).2)

#print axioms actual_canonical_pinned_record_jets_scratch
end
end RectangularH3.FortyEight.SmallWide
