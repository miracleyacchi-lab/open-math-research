import CoreFanHigherActualDerivative534
import CoreFanHigherGramAlignment565

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap MvPolynomial RectangularH3.Contact
noncomputable section

/-- Joint original-pair base point for the literal higher record and any
required raw Gram rank open. The third marks and raw extras are frozen in
the extension while taking the differential of the physical record. -/
theorem higher_actual_derivative_aligned568 [IsAlgClosed ℂ] {a b c q : ℕ} (s : Strict a b c)
    (ha : 13≤a) (ha' : a≤24) (hb : 600≤b) (hc : 2*L a b≤c+5)
    (he : 3*b<deficit a b c)
    (hq : (q : ℤ) = ⌈((deficit a b c : ℕ) : ℝ) / L a b +
      max 0 ((L a b : ℝ) / ((c : ℝ) - L a b) - 1)⌉)
    {J : Type} (hRaw : (Arm293 a b c (expected a b c) ⊕ J → ℂ) → Prop)
    (hRawOpen : Generic hRaw)
    (hh : (deficit a b c + (b-(q+2))-1)/(b-(q+2))=q+1) :
    let B := b-(q+2)
    let E := deficit a b c
    let p := 2*q+1
    let s := a-p
    let k := q+2
    let r := expected a b c
    ∃ d, d+1=B ∧ ∃ mark : Fin k ↪ Fin p,
      ∀ (e₁ : Fin a ≃ HigherFirst432 p s) (e₂ : Fin b ≃ HigherSecond432 k d)
        (b₀ : Fin r ⊕ Fin E ≃ HigherFirst432 p s × HigherSecond432 k d)
        (F : FanPrivate344 (HigherMarked365 q) (Fin E) (Fin (d+1)))
        (P : HigherMarked365 q → Matrix (Fin (d+1)) (Fin E) ℂ),
        (∀ j, P j*F j=1) →
      ∀ {κ : Type} [Fintype κ] (I : range (fanPrivateProject344 F P) ≃ₗ[ℂ] (κ→ℂ)),
        let σ := HigherAmbientVar412 (HigherLiteralMarks416 (Fin r) (HigherFirst432 p s) (HigherSecond432 k d)) (Fin r) (Fin E)
        let scalar := ScalarGuardIndex199 mark s (Fin E)
        let M (z : σ → ℂ) := fanQuotientTail348 ((higherAmbientPoly412 (higherLiteralProductPoly416 b₀)).map (eval z))⁻¹
        let priv (z : σ → ℂ) : FanPrivate344 (HigherMarked365 q) (Fin E) (Fin (d+1)) :=
          fun i j l => M z j (b₀.symm (.inl (higherCanonicalRows355 q (higherMarkedRow365 i)),.inr l))
        let scal (z : σ → ℂ) : scalar → ℂ :=
          fun i => M z i.2 (b₀.symm ((higherScalarCell432 mark i.1).1,.inl (higherScalarCell432 mark i.1).2))
        let literal (z : σ → ℂ) := Sum.elim (scal z) (I (higherPhysicalGraph431 F (priv z) P))
        ∀ actual : (σ → ℂ) → Prop, Generic actual →
        ∃ (t : HigherGramExtra565 J c r → ℂ) (z : σ → ℂ),
          hRaw (higherGramExtension565 e₁ e₂ t z) ∧ actual z ∧ ((higherAmbientPoly412 (higherLiteralProductPoly416 b₀)).map (eval z)).det≠0 ∧
          (∀ j, (P j * priv z j).det≠0) ∧
          ∃ dj : (σ → ℂ) →L[ℂ] (scalar ⊕ κ → ℂ),
            HasStrictFDerivAt literal dj z ∧
            let J := ((LinearEquiv.sumPiEquivProdPi ℂ scalar κ (fun _ => ℂ)).trans
              ((LinearEquiv.refl ℂ (scalar → ℂ)).prodCongr I.symm)).toLinearMap.comp dj.toLinearMap
            Function.Surjective J ∧ ∀ v, J v = 0 ↔ dj v = 0 := by
  obtain ⟨d,hd,mark,hRecord⟩ := higher_actual_derivative534 s ha ha' hb hc he hq hh
  refine ⟨d,hd,mark,?_⟩
  dsimp only
  intro e₁ e₂ b₀ F P hP κ hκ I actual hActual
  obtain ⟨t,hGramOpen⟩ := higher_gram_fixed_extension_generic565
    (E:=deficit a b c) e₁ e₂ hRaw hRawOpen
  obtain ⟨z,⟨hzRaw,hzActual⟩,hdet,hPriv,dj,hDj,hJ,hKer⟩ :=
    hRecord b₀ F P hP I _ (hGramOpen.and hActual)
  exact ⟨t,z,hzRaw,hzActual,hdet,hPriv,dj,hDj,hJ,hKer⟩

#print axioms higher_actual_derivative_aligned568
end
end RectangularH3.FortyEight.SmallWide
