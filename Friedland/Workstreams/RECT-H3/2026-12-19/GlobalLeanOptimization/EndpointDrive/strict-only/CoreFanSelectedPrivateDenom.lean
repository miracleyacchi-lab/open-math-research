import CoreFanHigherAmbientLiteral438
import CoreFanPhysicalSectionJet617
namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 210000 in
theorem actual_private_denominator_eventual_scratch {m d p s r E : ℕ} {κ : Type}
    (hm : 0<m) (rows : HigherUpperRows354 m ≃ Fin p)
    (w : Fin (m+2) ≃ HigherMarked365 m)
    (mark : Fin (m+2) ↪ Fin p) (hMark : mark=higherMark369 hm rows w)
    (b : Fin r ⊕ Fin E ≃ HigherFirst432 p s × HigherSecond432 (m+2) d)
    (F : FanPrivate344 (HigherMarked365 m) (Fin E) (Fin (d+1)))
    (P : HigherMarked365 m → Matrix (Fin (d+1)) (Fin E) ℂ)
    (hP : ∀ i, P i*F i=1)
    (I : range (fanPrivateProject344 F P) ≃ₗ[ℂ] (κ→ℂ))
    (Z : ℂ → HigherPinnedAmbient571 p s (m+2) d r E → ℂ) (hCont : ContinuousAt Z 0) :
    let A (t : ℂ) := (higherAmbientPoly412 (higherLiteralProductPoly416 b)).map (eval (Z t))
    let M (t : ℂ) := fanQuotientTail348 (A t)⁻¹
    let V (t : ℂ) (i : HigherMarked365 m)  : Matrix (Fin E) (Fin (d+1)) ℂ :=
      fun q j => M t q (b.symm (.inl (rows (higherMarkedRow365 i)),.inr j))
    IsUnit (A 0).det →
    (∀ i, IsUnit (P i*V 0 i).det) →
    (∀ t i, (fun q j => M t q (b.symm (.inl (mark i),.inr j)))=V t (w i)) ∧
    ∀ᶠ t in 𝓝 (0:ℂ), IsUnit (A t).det ∧
      ∀ i, IsUnit (P (w i)*(show Matrix (Fin E) (Fin (d+1)) ℂ from fun q j => M t q (b.symm (.inl (mark i),.inr j)))).det := by
  classical
  dsimp only
  intro hA hV
  obtain ⟨den,_,hDen⟩ := higherAmbientLiteral438 rows mark b F P hP I
  have hDen₀ : eval (Z 0) den≠0 := ((hDen (Z 0)).1).2 ⟨hA.ne_zero,fun i => (hV i).ne_zero⟩
  have hr (i : Fin (m+2)) : mark i=rows (higherMarkedRow365 (w i)) := by
    rw [hMark]
    rfl
  refine ⟨fun t i => by rw [hr],?_⟩
  filter_upwards [eval_principal_eventually617 den Z hCont hDen₀] with t ht
  obtain ⟨hAt,hVt⟩ := ((hDen (Z t)).1).1 ht
  refine ⟨isUnit_iff_ne_zero.mpr hAt,?_⟩
  intro i
  rw [hr]
  exact isUnit_iff_ne_zero.mpr (hVt (w i))

#print axioms actual_private_denominator_eventual_scratch
end
end RectangularH3.FortyEight.SmallWide
