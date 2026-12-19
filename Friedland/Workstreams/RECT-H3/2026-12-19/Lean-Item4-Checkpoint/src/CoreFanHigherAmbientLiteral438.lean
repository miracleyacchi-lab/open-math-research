import CoreFanHigherActualIntrinsic435
import CoreFanHigherRationalRecord437
import CoreFanHigherAmbientRational413

/-! One fixed numerator/denominator chart on original physical marks and
complement entries. Its values are the exact actual scalar cells and
intrinsic projected graph, with no separately chosen tangent model. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap MvPolynomial
noncomputable section

theorem higherAmbientLiteral438 {m d p s r : ℕ} {Q κ : Type}
    [Fintype Q] [DecidableEq Q]
    (e : HigherUpperRows354 m ≃ Fin p) (mark : Fin (m+2) ↪ Fin p)
    (b : Fin r ⊕ Q ≃ HigherFirst432 p s × HigherSecond432 (m+2) d)
    (F : FanPrivate344 (HigherMarked365 m) Q (Fin (d+1)))
    (P : HigherMarked365 m → Matrix (Fin (d+1)) Q ℂ)
    (hP : ∀ j,P j*F j=1)
    (I : range (fanPrivateProject344 F P) ≃ₗ[ℂ] (κ→ℂ)) :
    let σ := HigherAmbientVar412 (HigherLiteralMarks416 (Fin r) (HigherFirst432 p s) (HigherSecond432 (m+2) d)) (Fin r) Q
    ∃ (den : MvPolynomial σ ℂ) (num : (ScalarGuardIndex199 mark s Q ⊕ κ) → MvPolynomial σ ℂ),
      ∀ z : σ → ℂ,
        let A := (higherAmbientPoly412 (higherLiteralProductPoly416 b)).map (eval z)
        let M := fanQuotientTail348 A⁻¹
        let priv : FanPrivate344 (HigherMarked365 m) Q (Fin (d+1)) :=
          fun i q j => M q (b.symm (.inl (e (higherMarkedRow365 i)),.inr j))
        let scal : ScalarGuardIndex199 mark s Q → ℂ :=
          fun i => M i.2 (b.symm ((higherScalarCell432 mark i.1).1,.inl (higherScalarCell432 mark i.1).2))
        (eval z den≠0 ↔ A.det≠0 ∧ ∀ i, (P i*priv i).det≠0) ∧
        (eval z den≠0 → (fun i => eval z (num i)/eval z den) =
          Sum.elim scal (I (higherPhysicalGraph431 F priv P))) := by
  let B := higherLiteralProductPoly416 b
  let D := higherAmbientDen413 B
  let A (i : HigherMarked365 m) : Matrix Q (Fin (d+1))
      (MvPolynomial (HigherAmbientVar412 (HigherLiteralMarks416 (Fin r) (HigherFirst432 p s)
        (HigherSecond432 (m+2) d)) (Fin r) Q) ℂ) :=
    fun q j => higherAmbientNum413 B (.inr (q,b.symm (.inl (e (higherMarkedRow365 i)),.inr j)))
  let Ns (i : ScalarGuardIndex199 mark s Q) :=
    higherAmbientNum413 B (.inr (i.2,b.symm ((higherScalarCell432 mark i.1).1,.inl (higherScalarCell432 mark i.1).2)))
  obtain ⟨den,num,hDen,hNum⟩ := higherRationalRecord437 A D Ns F P hP I
  refine ⟨den,num,fun z => ?_⟩
  let T := (higherAmbientPoly412 B).map (eval z)
  let M := fanQuotientTail348 T⁻¹
  let priv : FanPrivate344 (HigherMarked365 m) Q (Fin (d+1)) :=
    fun i q j => M q (b.symm (.inl (e (higherMarkedRow365 i)),.inr j))
  let scal : ScalarGuardIndex199 mark s Q → ℂ :=
    fun i => M i.2 (b.symm ((higherScalarCell432 mark i.1).1,.inl (higherScalarCell432 mark i.1).2))
  have hd : eval z D=T.det := by exact (eval z).map_det _
  have hp' (hD : eval z D≠0) : (fun i => (eval z D)⁻¹ • (A i).map (eval z))=priv := by
    funext i q j
    have h := congrFun (higherAmbient_rational413 B z hD)
      (.inr (q,b.symm (.inl (e (higherMarkedRow365 i)),.inr j)))
    change eval z (A i q j) / eval z D = priv i q j at h
    change (eval z D)⁻¹ * eval z (A i q j)=priv i q j
    rw [mul_comm,←div_eq_mul_inv,h]
  have hs' (hD : eval z D≠0) : (fun i => eval z (Ns i)/eval z D)=scal := by
    funext i
    exact congrFun (higherAmbient_rational413 B z hD)
      (.inr (i.2,b.symm ((higherScalarCell432 mark i.1).1,.inl (higherScalarCell432 mark i.1).2)))
  have hdet (hD : eval z D≠0) (i : HigherMarked365 m) :
      (P i * (A i).map (eval z)).det≠0 ↔ (P i*priv i).det≠0 := by
    rw [←congrFun (hp' hD) i]
    exact (higherChart_scale436 (1-F i*P i) (P i) ((A i).map (eval z)) _ (inv_ne_zero hD)).2.symm
  change (eval z den≠0 ↔ T.det≠0 ∧ ∀ i, (P i*priv i).det≠0) ∧
    (eval z den≠0 → _ = Sum.elim scal (I (higherPhysicalGraph431 F priv P)))
  constructor
  · constructor
    · intro hz
      obtain ⟨hD,hp⟩ := (hDen z).mp hz
      exact ⟨hd ▸ hD, fun i => (hdet hD i).mp (hp i)⟩
    · rintro ⟨hD,hp⟩
      have hzD : eval z D≠0 := hd.symm ▸ hD
      exact (hDen z).mpr ⟨hzD,fun i => (hdet hzD i).mpr (hp i)⟩
  · intro hz
    have hD := ((hDen z).mp hz).1
    rw [hNum z hz,hp' hD,hs' hD]

#print axioms higherAmbientLiteral438
end
end RectangularH3.FortyEight.SmallWide
