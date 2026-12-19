import CoreFanHigherAmbientLiteral438
import CoreFanHigherPinnedIntrinsic570Canonical
import CoreFanHigherPinnedParameters571

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap MvPolynomial
noncomputable section

theorem higher_pinned_rational572Canonical [IsAlgClosed ℂ] {a b c q : ℕ} (s : Strict a b c)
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
      ∃ hqPos : 0<q, mark = higherMark369 hqPos (higherCanonicalRows355 q) (higherMarkedIndex377 q) ∧
      ∀ (sel : Fin k ↪ Fin r) (b₀ : Fin r ⊕ Fin E ≃ HigherFirst432 p s × HigherSecond432 k d)
        (F : FanPrivate344 (HigherMarked365 q) (Fin E) (Fin (d+1)))
        (P : HigherMarked365 q → Matrix (Fin (d+1)) (Fin E) ℂ),
        (∀ j, P j*F j=1) →
      ∀ {κ : Type} (I : range (fanPrivateProject344 F P) ≃ₗ[ℂ] (κ→ℂ)),
        let σ := HigherAmbientVar412 (HigherLiteralMarks416 (Fin r) (HigherFirst432 p s) (HigherSecond432 k d)) (Fin r) (Fin E)
        ∃ (den : MvPolynomial σ ℂ) (num : (ScalarGuardIndex199 mark s (Fin E) ⊕ κ) → MvPolynomial σ ℂ),
        (∀ z : σ → ℂ,
          let A := (higherAmbientPoly412 (higherLiteralProductPoly416 b₀)).map (eval (higherPin571 mark sel z))
          let M := fanQuotientTail348 A⁻¹
          let priv : FanPrivate344 (HigherMarked365 q) (Fin E) (Fin (d+1)) :=
            fun i j l => M j (b₀.symm (.inl (higherCanonicalRows355 q (higherMarkedRow365 i)),.inr l))
          let scal : ScalarGuardIndex199 mark s (Fin E) → ℂ :=
            fun i => M i.2 (b₀.symm ((higherScalarCell432 mark i.1).1,.inl (higherScalarCell432 mark i.1).2))
          (eval z den≠0 ↔ A.det≠0 ∧ ∀ j, (P j * priv j).det≠0) ∧
            (eval z den≠0 → (fun i => eval z (num i)/eval z den) =
              Sum.elim scal (I (higherPhysicalGraph431 F priv P)))) ∧
        ∀ guard : MvPolynomial (ScalarGuardIndex199 mark s (Fin E) ⊕ κ) ℂ, guard≠0 →
          ∃ z : σ→ℂ, eval z den≠0 ∧ eval (fun i => eval z (num i)/eval z den) guard≠0 := by
  obtain ⟨d,hd,mark,hqPos,hMark,h⟩ := higher_pinned_intrinsic570Canonical s ha ha' hb hc he hq hh
  refine ⟨d,hd,mark,hqPos,hMark,fun sel b₀ F P hP κ I => ?_⟩
  obtain ⟨den,num,hr⟩ := higherAmbientLiteral438 (higherCanonicalRows355 q) mark b₀ F P hP I
  refine ⟨higherPinPoly571 mark sel den,fun i => higherPinPoly571 mark sel (num i),?_,?_⟩
  · intro z
    rw [higher_pin_poly_eval571]
    refine ⟨(hr _).1,fun hz => ?_⟩
    have hEq := (hr (higherPin571 mark sel z)).2 hz
    rw [← hEq]
    funext i
    exact congrArg (fun v : ℂ => v / eval (higherPin571 mark sel z) den)
      (higher_pin_poly_eval571 mark sel z (num i))
  · intro guard hg
    obtain ⟨z,hx,hy,hD,hp,hg'⟩ := h sel b₀ F P hP I guard hg
    have he := higher_pin_eq_self571 mark sel z ⟨hx,hy⟩
    have hz := (hr z).1.mpr ⟨hD,hp⟩
    refine ⟨z,by rwa [higher_pin_poly_eval571,he],?_⟩
    have hRe : (fun i => eval z (higherPinPoly571 mark sel (num i)) /
        eval z (higherPinPoly571 mark sel den)) = fun i => eval z (num i)/eval z den := by
      funext i
      simp only [higher_pin_poly_eval571,he]
    rwa [hRe,(hr z).2 hz]

#print axioms higher_pinned_rational572Canonical
end
end RectangularH3.FortyEight.SmallWide
