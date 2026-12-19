import CoreFanHigherJointCore365
import CoreFanHigherCandidate366

/-! Remove the normalized-coordinate restriction from joint HIGHER.
The direct-sum candidate is supplied in the original quotient coordinates;
all pivots, stand-in first h planes and the polynomial are read there. -/
namespace RectangularH3.FortyEight.SmallWide
open LinearMap Module Matrix MvPolynomial
noncomputable section

def higherOriginalCandidate367 {m d : ℕ} {Q : Type}
    (A : (Fin m → HigherV216 ℂ d) →ₗ[ℂ] (Q→ℂ))
    (B C₀ : HigherV216 ℂ d →ₗ[ℂ] (Q→ℂ)) :
    HigherMarked365 m → HigherV216 ℂ d →ₗ[ℂ] (Q→ℂ) :=
  fun j => Option.elim j C₀ (fun i => Option.elim i B
    (fun k => A.comp (LinearMap.single ℂ (fun _ : Fin m => HigherV216 ℂ d) k)))

theorem higherJointOriginal367 [IsAlgClosed ℂ] {m d D : ℕ} {Q : Type} [Fintype Q]
    (A : (Fin m → HigherV216 ℂ d) →ₗ[ℂ] (Q→ℂ))
    (B C₀ : HigherV216 ℂ d →ₗ[ℂ] (Q→ℂ))
    (hDim : Fintype.card Q=m*(d+1)+D)
    (ha : Function.Injective A)
    (hb : Function.Surjective (fun z : (Fin m → HigherV216 ℂ d) × HigherV216 ℂ d =>
      A z.1+B z.2))
    (hc : Function.Surjective (fun z : (Fin m → HigherV216 ℂ d) × HigherV216 ℂ d =>
      A z.1+C₀ z.2))
    (ht : ∀ (i : Fin m) (x : Fin m → HigherV216 ℂ d) (v : HigherV216 ℂ d),
      x i=0 → A x+B v=0 → v=0)
    (R : HigherMarked365 m → Matrix Q Q ℂ)
    (P : HigherMarked365 m → Matrix (Fin (d+1)) Q ℂ)
    (guard : MvPolynomial (HigherJointIndex365 m d Q) ℂ)
    (hp : ∀ j, (P j * LinearMap.toMatrix' (higherOriginalCandidate367 A B C₀ j)).det≠0)
    (hg : eval (higherAllMarkedGraph365 R P (fun j => LinearMap.toMatrix'
      (higherOriginalCandidate367 A B C₀ j))) guard≠0) :
    ∃ f : (HigherRows213 (Option (Fin m)) m → HigherV216 ℂ d) →ₗ[ℂ] (Q→ℂ),
      HigherAllProducts213 f ∧
      Function.Surjective (fun v : Option (Fin m) → HigherV216 ℂ d =>
        ∑ i, f (Pi.single (higherOldRow214 i m) (v i))) ∧
      (∀ j, (P j * LinearMap.toMatrix' (higherPhysicalRow365 f (higherMarkedRow365 j))).det≠0) ∧
      (∀ i : Option (Fin m), LinearMap.range (higherPhysicalRow365 f (higherOldRow214 i m)) =
        LinearMap.range (higherOriginalCandidate367 A B C₀ (.some i))) ∧
      eval (higherAllMarkedGraph365 R P
        (fun j => LinearMap.toMatrix' (higherPhysicalRow365 f (higherMarkedRow365 j)))) guard≠0 := by
  obtain ⟨iso,F,Z,hA,hB,hC,hF,hZ,hi⟩ := higherCandidate_normalize366 A B C₀ hDim ha hb hc ht
  let O := higherPhysicalQuotient364 iso
  have he (j : HigherMarked365 m) :
      O.toLinearMap.comp (higherCandidatePlane365 F Z j) = higherOriginalCandidate367 A B C₀ j := by
    cases j with
    | none => exact hC
    | some i =>
      cases i with
      | none => exact hB
      | some i =>
        apply LinearMap.ext
        intro v
        change O ((Pi.single i v : Fin m → HigherV216 ℂ d),0) = A (Pi.single i v)
        exact hA _
  have hM : (fun j => LinearMap.toMatrix' (O.toLinearMap.comp (higherCandidatePlane365 F Z j))) =
      (fun j => LinearMap.toMatrix' (higherOriginalCandidate367 A B C₀ j)) :=
    funext fun j => congrArg LinearMap.toMatrix' (he j)
  obtain ⟨f,hf,hSpan,hp',hr',hg'⟩ := higherJointCore365 iso F Z hF hZ hi R P guard
    (fun j => by rw [he]; exact hp j)
    (by rw [hM]; exact hg)
  exact ⟨f,hf,hSpan,hp',fun i => (hr' i).trans (congrArg LinearMap.range (he (.some i))),hg'⟩

#print axioms higherJointOriginal367
end
end RectangularH3.FortyEight.SmallWide
