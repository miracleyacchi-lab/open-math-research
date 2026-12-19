import CoreFanHigherAmbientLiteral438

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap MvPolynomial
noncomputable section

theorem higher_actual_rational439 [IsAlgClosed ℂ] {a b c q : ℕ} (s : Strict a b c)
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
      ∀ (b₀ : Fin r ⊕ Fin E ≃ HigherFirst432 p s × HigherSecond432 k d)
        (F : FanPrivate344 (HigherMarked365 q) (Fin E) (Fin (d+1)))
        (P : HigherMarked365 q → Matrix (Fin (d+1)) (Fin E) ℂ),
        (∀ j, P j*F j=1) →
      ∀ {κ : Type} (I : range (fanPrivateProject344 F P) ≃ₗ[ℂ] (κ→ℂ)),
        let σ := HigherAmbientVar412 (HigherLiteralMarks416 (Fin r) (HigherFirst432 p s) (HigherSecond432 k d)) (Fin r) (Fin E)
        ∃ (den : MvPolynomial σ ℂ) (num : (ScalarGuardIndex199 mark s (Fin E) ⊕ κ) → MvPolynomial σ ℂ),
        (∀ z : σ → ℂ,
          let A := (higherAmbientPoly412 (higherLiteralProductPoly416 b₀)).map (eval z)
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
  obtain ⟨d,hd,mark,h⟩ := higher_actual_intrinsic435 s ha ha' hb hc he hq hh
  refine ⟨d,hd,mark,fun b₀ F P hP κ I => ?_⟩
  obtain ⟨den,num,hr⟩ := higherAmbientLiteral438 (higherCanonicalRows355 q) mark b₀ F P hP I
  refine ⟨den,num,hr,?_⟩
  intro guard hg
  obtain ⟨z,hD,hp,hg⟩ := h b₀ F P hP I guard hg
  have hz := (hr z).1.mpr ⟨hD,hp⟩
  refine ⟨z,hz,?_⟩
  rw [(hr z).2 hz]
  exact hg

#print axioms higher_actual_rational439
end
end RectangularH3.FortyEight.SmallWide
