import CoreFanPhysicalCross320
namespace RectangularH3.FortyEight.SmallWide
open LinearMap Module
noncomputable section
set_option maxHeartbeats 400000
variable {U V : Type*} [DecidableEq U] [DecidableEq V]
variable {k m d : ℕ}

/-- Select the actual contact columns inside the precise recorded domain,
then obtain surjectivity of the corresponding derivative readout in its
record directions. -/
theorem physical_low_charge_input321
    (first : Fin k ↪ U) (second : Fin k ↪ V)
    (S D : Submodule ℂ (U → V → ℂ))
    (other : ∀ i : Fin k, Fin (k-1) ≃ {j : Fin k // j ≠ i})
    {W : Fin k → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    (Q : ∀ i, (V → ℂ) →ₗ[ℂ] W i)
    (hQ : ∀ i (z : literalCrossDomain320 (first i) (second i) S), Q i z.val.2 = 0)
    (hOwn : ∀ i, Q i (Pi.single (second i) 1) = 0)
    (hOther : ∀ i, LinearIndependent ℂ
      (fun j => Q i (Pi.single (second (other i j).val) 1)))
    (hDim : ∀ i, m ≤ finrank ℂ ↥(literalCrossDomain320 (first i) (second i) S))
    (hRecord : ∀ i (z : literalCrossDomain320 (first i) (second i) S),
      literalCrossMap320 (first i) (second i) z.val ∈ D)
    {E : Type*} [AddCommGroup E] [Module ℂ E]
    (test : Fin k → E →ₗ[ℂ] (Fin d → ℂ))
    (htest : ∀ i, Function.Surjective (test i)) :
    ∃ base : ∀ i, Fin m → literalCrossDomain320 (first i) (second i) S,
      let cross : Fin k × Fin m → D := fun ij =>
        ⟨literalCrossMap320 (first ij.1) (second ij.1) (base ij.1 ij.2).val,
          hRecord ij.1 (base ij.1 ij.2)⟩
      LinearIndependent ℂ cross ∧ Function.Surjective (coreSmallEval278 cross test) := by
  obtain ⟨base,_,hb⟩ := physical_low_cross320 first second S other Q hQ hOwn hOther hDim
  refine ⟨base,?_⟩
  let cross : Fin k × Fin m → D := fun ij =>
    ⟨literalCrossMap320 (first ij.1) (second ij.1) (base ij.1 ij.2).val,
      hRecord ij.1 (base ij.1 ij.2)⟩
  have h : LinearIndependent ℂ cross := LinearIndependent.of_comp D.subtype
    (show LinearIndependent ℂ (D.subtype ∘ cross) from hb)
  exact ⟨h,core_small_eval_onto278 _ h test htest⟩

#print axioms physical_low_charge_input321
end
end RectangularH3.FortyEight.SmallWide
