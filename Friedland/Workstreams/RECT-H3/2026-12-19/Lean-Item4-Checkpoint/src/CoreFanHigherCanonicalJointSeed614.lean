import CoreFanHigherPinnedCanonicalGeneric612
import CoreFanPinnedForeignGram586

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap MvPolynomial RectangularH3.Contact
noncomputable section

/-- The scalar/private graph derivative remains surjective on the chart
where all selected literal marked pairs are held fixed. -/
theorem higher_canonical_joint_seed614 [IsAlgClosed ℂ] {a b c q : ℕ} (s : Strict a b c)
    (ha : 13≤a) (ha' : a≤24) (hb : 600≤b) (hc : 2*L a b≤c+5)
    (he : 3*b<deficit a b c)
    (hq : (q : ℤ) = ⌈((deficit a b c : ℕ) : ℝ) / L a b +
      max 0 ((L a b : ℝ) / ((c : ℝ) - L a b) - 1)⌉)
    {J : Type} (Praw : (Arm293 a b c (expected a b c) ⊕ J → ℂ) → Prop)
    (hRaw : Generic Praw)
    (hh : (deficit a b c + (b-(q+2))-1)/(b-(q+2))=q+1) :
    let B := b-(q+2)
    let E := deficit a b c
    let p := 2*q+1
    let s := a-p
    let k := q+2
    let r := expected a b c
    ∃ d, d+1=B ∧ ∃ mark : Fin k ↪ Fin p,
      ∃ hqPos : 0<q, mark = higherMark369 hqPos (higherCanonicalRows355 q) (higherMarkedIndex377 q) ∧
      ∀ (e₁ : Fin a ≃ HigherFirst432 p s) (e₂ : Fin b ≃ HigherSecond432 k d)
        (sel : Fin k ↪ Fin r) (b₀ : Fin r ⊕ Fin E ≃ HigherFirst432 p s × HigherSecond432 k d)
        (F : FanPrivate344 (HigherMarked365 q) (Fin E) (Fin (d+1)))
        (P : HigherMarked365 q → Matrix (Fin (d+1)) (Fin E) ℂ),
        (∀ j, P j*F j=1) →
      ∀ {κ : Type} [Fintype κ] (I : range (fanPrivateProject344 F P) ≃ₗ[ℂ] (κ→ℂ)),
        let σ := HigherAmbientVar412 (HigherLiteralMarks416 (Fin r) (HigherFirst432 p s) (HigherSecond432 k d)) (Fin r) (Fin E)
        let scalar := ScalarGuardIndex199 mark s (Fin E)
        let A (z : σ → ℂ) := (higherAmbientPoly412 (higherLiteralProductPoly416 b₀)).map (eval (higherPin571 mark sel z))
        let M (z : σ → ℂ) := fanQuotientTail348 ((higherAmbientPoly412 (higherLiteralProductPoly416 b₀)).map (eval (higherPin571 mark sel z)))⁻¹
        let priv (z : σ → ℂ) : FanPrivate344 (HigherMarked365 q) (Fin E) (Fin (d+1)) :=
          fun i j l => M z j (b₀.symm (.inl (higherCanonicalRows355 q (higherMarkedRow365 i)),.inr l))
        let scal (z : σ → ℂ) : scalar → ℂ :=
          fun i => M z i.2 (b₀.symm ((higherScalarCell432 mark i.1).1,.inl (higherScalarCell432 mark i.1).2))
        let literal (z : σ → ℂ) := Sum.elim (scal z) (I (higherPhysicalGraph431 F (priv z) P))
        ∃ (t : HigherGramExtra565 J c r → ℂ)
          (U : Matrix (HigherFirst432 p s) (HigherFirst432 p s) ℂ)
          (V : Matrix (HigherSecond432 k d) (HigherSecond432 k d) ℂ) (z : σ → ℂ),
          IsUnit U.det ∧ IsUnit V.det ∧
          Praw (higherGramExtension565 e₁ e₂ t (pinnedFrameAction584 U V (higherPin571 mark sel z))) ∧
          (A z).det ≠ 0 ∧
          (∀ j, (P j * priv z j).det≠0) ∧
          ∃ dj : (σ → ℂ) →L[ℂ] (scalar ⊕ κ → ℂ),
            HasStrictFDerivAt literal dj z ∧
            let J := ((LinearEquiv.sumPiEquivProdPi ℂ scalar κ (fun _ => ℂ)).trans
              ((LinearEquiv.refl ℂ (scalar → ℂ)).prodCongr I.symm)).toLinearMap.comp dj.toLinearMap
            Function.Surjective J ∧ ∀ v, J v = 0 ↔ dj v = 0 := by
  obtain ⟨d,hd,mark,hqPos,hMark,hPinned⟩ :=
    higher_pinned_canonical_generic612 s ha ha' hb hc he hq hh
  refine ⟨d,hd,mark,hqPos,hMark,?_⟩
  dsimp only
  intro e₁ e₂ sel b₀ F P hP κ _ I
  obtain ⟨t,U,V,hU,hV,hOpen⟩ :=
    pinned_foreign_gram_open586 (E:=deficit a b c) e₁ e₂ mark sel Praw hRaw
  obtain ⟨z,hr,hDeriv⟩ := (hOpen.and (hPinned sel b₀ F P hP I)).nonempty
  exact ⟨t,U,V,z,hU,hV,hr,hDeriv⟩

#print axioms higher_canonical_joint_seed614
end
end RectangularH3.FortyEight.SmallWide
