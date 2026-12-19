import CoreFanHigherIntrinsicFrame431
import CoreFanPinnedPhysicalCancellation588

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap
noncomputable section

theorem higher_affine_record_jet621 {σ S κ H O I : Type} [Fintype σ] [Fintype S]
    [Fintype κ] [Fintype H] [Fintype O] [Fintype I] [DecidableEq O] [DecidableEq I]
    (F : FanPrivate344 H O I) (P : H → Matrix I O ℂ)
    (I₀ : range (fanPrivateProject344 F P) ≃ₗ[ℂ] (κ → ℂ))
    (A : (σ → ℂ) → FanPrivate344 H O I) (s : (σ → ℂ) → S → ℂ)
    (z v : σ → ℂ) (dj : (σ → ℂ) →L[ℂ] (S ⊕ κ → ℂ))
    (hd : HasStrictFDerivAt (fun x => Sum.elim (s x) (I₀ (higherPhysicalGraph431 F (A x) P))) dj z) :
    (∀ i, HasDerivAt (fun t : ℂ => s (z+t • v) i) (dj v (.inl i)) 0) ∧
    (∀ i o j, HasDerivAt (fun t : ℂ => (higherPhysicalGraph431 F (A (z+t • v)) P).val i o j)
      ((I₀.symm (fun k => dj v (.inr k))).val i o j) 0) := by
  have hv : HasDerivAt (fun t : ℂ => z+t • v) v 0 := by
    simpa using (((hasDerivAt_id' (0:ℂ)).smul_const v).const_add z)
  have hh := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hv (by simp)
  constructor
  · intro i
    exact (ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : S ⊕ κ => ℂ) (.inl i)).hasFDerivAt.comp_hasDerivAt 0 hh
  · intro i o j
    let read : (S ⊕ κ → ℂ) →ₗ[ℂ] ℂ :=
      ⟨⟨fun x => (I₀.symm (fun k => x (.inr k))).val i o j,
        fun x y => by
          change (I₀.symm ((fun k => x (.inr k)) + (fun k => y (.inr k)))).val i o j = _
          simp⟩,fun c x => by
        change (I₀.symm (c • (fun k => x (.inr k)))).val i o j = _
        simp⟩
    classical
    let C : (S ⊕ κ → ℂ) →L[ℂ] ℂ :=
      ∑ k : S ⊕ κ, read (Pi.single k 1) • ContinuousLinearMap.proj k
    have hC (x : S ⊕ κ → ℂ) : C x=read x := by
      have he : (∑ k : S ⊕ κ, x k • Pi.single k (1:ℂ)) = x := by
        funext k
        simp [Finset.sum_apply,Pi.single_apply,smul_eq_mul,mul_ite]
      conv_rhs => rw [← he, map_sum]
      simp [C,smul_eq_mul,map_smul,mul_comm]
    have ht := C.hasFDerivAt.comp_hasDerivAt 0 hh
    change HasDerivAt (fun t => C (Sum.elim (s (z+t • v))
      (I₀ (higherPhysicalGraph431 F (A (z+t • v)) P)))) (C (dj v)) 0 at ht
    simpa only [hC,read,LinearMap.coe_mk,AddHom.coe_mk,Sum.elim_inr,
      LinearEquiv.symm_apply_apply] using ht

theorem higher_rebased_affine_record_jet621 {σ S κ H O I : Type} [Fintype σ] [Fintype S]
    [Fintype κ] [Fintype H] [Fintype O] [Fintype I] [DecidableEq O] [DecidableEq I]
    (F : FanPrivate344 H O I) (P : H → Matrix I O ℂ)
    (hP : ∀ i, P i*F i=1)
    (I₀ : range (fanPrivateProject344 F P) ≃ₗ[ℂ] (κ → ℂ))
    (A : (σ → ℂ) → FanPrivate344 H O I) (s : (σ → ℂ) → S → ℂ)
    (z : σ → ℂ) (dj : (σ → ℂ) →L[ℂ] (S ⊕ κ → ℂ))
    (hBase : ∀ i, IsUnit (P i*A z i).det)
    (hd : HasStrictFDerivAt (fun x => Sum.elim (s x) (I₀ (higherPhysicalGraph431 F (A x) P))) dj z)
    (hOn : Function.Surjective dj) :
    let F₀ := higherPrivateNormalize579 (A z) P
    ∃ J : (σ → ℂ) →ₗ[ℂ] ((S → ℂ) × range (fanPrivateProject344 F₀ P)),
      Function.Surjective J ∧
      ∀ v, (∀ i, HasDerivAt (fun t : ℂ => s (z+t • v) i) ((J v).1 i) 0) ∧
        (∀ i o j, HasDerivAt (fun t : ℂ => (higherPhysicalGraph431 F (A (z+t • v)) P).val i o j)
          ((J v).2.val i o j) 0) := by
  let F₀ := higherPrivateNormalize579 (A z) P
  have heq := private_project_range_rebase579 F F₀ P hP
    (higher_private_normalization_left579 (A z) P hBase)
  let E := LinearEquiv.ofEq _ _ heq
  let L := (LinearEquiv.sumPiEquivProdPi ℂ S κ (fun _ => ℂ)).trans
    ((LinearEquiv.refl ℂ (S → ℂ)).prodCongr (I₀.symm.trans E))
  refine ⟨L.toLinearMap.comp dj.toLinearMap,L.surjective.comp hOn,fun v => ?_⟩
  exact higher_affine_record_jet621 F P I₀ A s z v dj hd

#print axioms higher_rebased_affine_record_jet621
end
end RectangularH3.FortyEight.SmallWide
