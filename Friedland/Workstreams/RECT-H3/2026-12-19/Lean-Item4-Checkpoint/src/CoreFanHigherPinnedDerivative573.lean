import CoreFanHigherPinnedRational572
import CoreFanPhysicalDominantSeed491
import CoreFanRecordAligned304
import CoreFanPhysicalSeedGerm413

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap MvPolynomial RectangularH3.Contact
noncomputable section

/-- The scalar/private graph derivative remains surjective on the chart
where all selected literal marked pairs are held fixed. -/
theorem higher_pinned_actual_derivative573 [IsAlgClosed ℂ] {a b c q : ℕ} (s : Strict a b c)
    (ha : 13≤a) (ha' : a≤24) (hb : 600≤b) (hc : 2*L a b≤c+5)
    (he : 3*b<deficit a b c)
    (hq : (q : ℤ) = ⌈((deficit a b c : ℕ) : ℝ) / L a b +
      max 0 ((L a b : ℝ) / ((c : ℝ) - L a b) - 1)⌉)
    (hh : (deficit a b c + (b-(q+2))-1)/(b-(q+2))=q+1) :
    let B := b-(q+2)
    let E := deficit a b c
    let p := 2*q+1
    let s := a-p
    let k := q+2
    let r := expected a b c
    ∃ d, d+1=B ∧ ∃ mark : Fin k ↪ Fin p,
      ∀ (sel : Fin k ↪ Fin r) (b₀ : Fin r ⊕ Fin E ≃ HigherFirst432 p s × HigherSecond432 k d)
        (F : FanPrivate344 (HigherMarked365 q) (Fin E) (Fin (d+1)))
        (P : HigherMarked365 q → Matrix (Fin (d+1)) (Fin E) ℂ),
        (∀ j, P j*F j=1) →
      ∀ {κ : Type} [Fintype κ] (I : range (fanPrivateProject344 F P) ≃ₗ[ℂ] (κ→ℂ)),
        let σ := HigherAmbientVar412 (HigherLiteralMarks416 (Fin r) (HigherFirst432 p s) (HigherSecond432 k d)) (Fin r) (Fin E)
        let scalar := ScalarGuardIndex199 mark s (Fin E)
        let M (z : σ → ℂ) := fanQuotientTail348 ((higherAmbientPoly412 (higherLiteralProductPoly416 b₀)).map (eval (higherPin571 mark sel z)))⁻¹
        let priv (z : σ → ℂ) : FanPrivate344 (HigherMarked365 q) (Fin E) (Fin (d+1)) :=
          fun i j l => M z j (b₀.symm (.inl (higherCanonicalRows355 q (higherMarkedRow365 i)),.inr l))
        let scal (z : σ → ℂ) : scalar → ℂ :=
          fun i => M z i.2 (b₀.symm ((higherScalarCell432 mark i.1).1,.inl (higherScalarCell432 mark i.1).2))
        let literal (z : σ → ℂ) := Sum.elim (scal z) (I (higherPhysicalGraph431 F (priv z) P))
        ∀ actual : (σ → ℂ) → Prop, Generic actual →
        ∃ z : σ → ℂ, actual z ∧ ((higherAmbientPoly412 (higherLiteralProductPoly416 b₀)).map (eval (higherPin571 mark sel z))).det≠0 ∧
          (∀ j, (P j * priv z j).det≠0) ∧
          ∃ dj : (σ → ℂ) →L[ℂ] (scalar ⊕ κ → ℂ),
            HasStrictFDerivAt literal dj z ∧
            let J := ((LinearEquiv.sumPiEquivProdPi ℂ scalar κ (fun _ => ℂ)).trans
              ((LinearEquiv.refl ℂ (scalar → ℂ)).prodCongr I.symm)).toLinearMap.comp dj.toLinearMap
            Function.Surjective J ∧ ∀ v, J v = 0 ↔ dj v = 0 := by
  classical
  obtain ⟨d,hd,mark,h⟩ := higher_pinned_rational572 s ha ha' hb hc he hq hh
  refine ⟨d,hd,mark,?_⟩
  dsimp only
  intro sel b₀ F P hP κ _ I actual hActual
  obtain ⟨den,num,hRead,hHit⟩ := h sel b₀ F P hP I
  dsimp only at hRead
  let r := expected a b c
  let E := deficit a b c
  let a₀ := a-(2*q+1)
  let S := ScalarGuardIndex199 mark a₀ (Fin E)
  let σ := HigherAmbientVar412
    (HigherLiteralMarks416 (Fin r) (HigherFirst432 (2*q+1) a₀) (HigherSecond432 (q+2) d)) (Fin r) (Fin E)
  let A (z : σ → ℂ) := (higherAmbientPoly412 (higherLiteralProductPoly416 b₀)).map (eval (higherPin571 mark sel z))
  let M (z : σ → ℂ) := fanQuotientTail348 (A z)⁻¹
  let priv (z : σ → ℂ) : FanPrivate344 (HigherMarked365 q) (Fin E) (Fin (d+1)) :=
    fun i j l => M z j (b₀.symm (.inl (higherCanonicalRows355 q (higherMarkedRow365 i)),.inr l))
  let scal (z : σ → ℂ) : S → ℂ :=
    fun i => M z i.2 (b₀.symm ((higherScalarCell432 mark i.1).1,.inl (higherScalarCell432 mark i.1).2))
  let literal (z : σ → ℂ) := Sum.elim (scal z) (I (higherPhysicalGraph431 F (priv z) P))
  have hNew (z : σ → ℂ) (hz : eval z den≠0) :
      literal z=fun i => eval z (num i)/eval z den := ((hRead z).2 hz).symm
  obtain ⟨z,hActual',hz,_,hr⟩ := fan_aligned_formal_record_of_seed304 den num 1 one_ne_zero
    actual hActual (physical_dominant_seed491 den num hHit)
  obtain ⟨dj,hDj,hEq,_⟩ := fan_rational_record_strictJac303 den num z hz
  have hOn : Function.Surjective dj := by
    intro y
    obtain ⟨v,hv⟩ := hr y
    exact ⟨v,(hEq v).trans hv⟩
  have hLit := physical_readback_principal_germ413 den 1 num literal
    (fun y hy _ => hNew y hy) z hz (by simp)
  obtain ⟨hA,hPriv⟩ := (hRead z).1.mp hz
  refine ⟨z,hActual',hA,hPriv,dj,hDj.congr_of_eventuallyEq hLit,?_⟩
  let L := (LinearEquiv.sumPiEquivProdPi ℂ S κ (fun _ => ℂ)).trans
    ((LinearEquiv.refl ℂ (S → ℂ)).prodCongr I.symm)
  change Function.Surjective (L.toLinearMap.comp dj.toLinearMap) ∧
    ∀ v, (L.toLinearMap.comp dj.toLinearMap) v=0 ↔ dj v=0
  refine ⟨L.surjective.comp hOn,fun v => ?_⟩
  change L (dj v)=0 ↔ dj v=0
  rw [← map_zero L,L.injective.eq_iff]

#print axioms higher_pinned_actual_derivative573
end
end RectangularH3.FortyEight.SmallWide
