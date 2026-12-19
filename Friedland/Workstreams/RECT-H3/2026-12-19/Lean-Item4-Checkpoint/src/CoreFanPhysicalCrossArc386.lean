import CoreFanPhysicalInverseJet384
import CoreFanPhysicalRowGauge380

/-! Literal inverse transport of moving cross velocities.
The private source basis derivative changes the cross column inside
its original pair domain, preserving the graph overhead. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Filter
open scoped Topology Matrix BigOperators
noncomputable section

variable {U B I : Type} [DecidableEq U] [Fintype B] [DecidableEq B] [DecidableEq I]

def physicalInverseSecondArc386 (A : Matrix B B ℂ) (y : ℂ → B ⊕ I → ℂ) (t : ℂ) :
    B ⊕ I → ℂ :=
  Sum.elim (((1+t • A : Matrix B B ℂ)⁻¹) *ᵥ (y t ∘ Sum.inl)) (y t ∘ Sum.inr)

omit [DecidableEq I] in
theorem physical_inverse_second_jet386
    (A : Matrix B B ℂ) (y : ℂ → B ⊕ I → ℂ) (dy : B ⊕ I → ℂ)
    (hY : ∀ j, HasDerivAt (fun t => y t j) (dy j) 0) (j : B ⊕ I) :
    HasDerivAt (fun t => physicalInverseSecondArc386 A y t j)
      (Sum.elim ((dy ∘ Sum.inl) - A *ᵥ (y 0 ∘ Sum.inl)) (dy ∘ Sum.inr) j) 0 := by
  rcases j with j | j
  · let N (t : ℂ) : Matrix B B ℂ := (1+t • A : Matrix B B ℂ)⁻¹
    let Y (t : ℂ) : Matrix B Unit ℂ := fun j _ => y t (.inl j)
    let dY : Matrix B Unit ℂ := fun j _ => dy (.inl j)
    have hn : ∀ i j, HasDerivAt (fun t => N t i j) ((-A) i j) 0 :=
      fun i j => physical_inverse_row_jet384 A i j
    have hy : ∀ i j, HasDerivAt (fun t => Y t i j) (dY i j) 0 := fun i _ => hY (.inl i)
    have h := fan_matrix_entry_deriv355 N Y (-A) dY hn hy j ()
    have h0 : N 0 = 1 := by simp [N]
    rw [h0,Matrix.one_mul] at h
    change HasDerivAt (fun t => (N t *ᵥ (y t ∘ Sum.inl)) j)
      (((dy ∘ Sum.inl) - A *ᵥ (y 0 ∘ Sum.inl)) j) 0
    have hfun : (fun t => (N t * Y t) j ()) = (fun t => (N t *ᵥ (y t ∘ Sum.inl)) j) := rfl
    rw [hfun,Matrix.add_apply] at h
    have he : ((-A) * Y 0) j () + dY j () =
        ((dy ∘ Sum.inl) - A *ᵥ (y 0 ∘ Sum.inl)) j := by
      change ((-A) *ᵥ (y 0 ∘ Sum.inl)) j + (dy ∘ Sum.inl) j = _
      simp [Matrix.neg_mulVec,sub_eq_add_neg,add_comm]
    rwa [he] at h
  · exact hY (.inr j)

theorem physical_inverse_cross_jet386
    (A : Matrix B B ℂ) (p : U) (i : I)
    (x : ℂ → U → ℂ) (y : ℂ → B ⊕ I → ℂ)
    (dx : U → ℂ) (dy : B ⊕ I → ℂ)
    (hX : ∀ j, HasDerivAt (fun t => x t j) (dx j) 0)
    (hY : ∀ j, HasDerivAt (fun t => y t j) (dy j) 0)
    (u : U) (j : B ⊕ I) :
    HasDerivAt
      (fun t => literalCrossMap320 p (.inr i) (x t,physicalInverseSecondArc386 A y t) u j)
      (literalCrossMap320 p (.inr i)
        (dx,Sum.elim ((dy ∘ Sum.inl) - A *ᵥ (y 0 ∘ Sum.inl)) (dy ∘ Sum.inr)) u j) 0 := by
  have h := physical_inverse_second_jet386 A y dy hY j
  by_cases hp : p=u <;> by_cases hj : Sum.inr i = j
  · simpa [literalCrossMap320,hp,hj,Pi.add_def] using h.add (hX u)
  · simpa [literalCrossMap320,hp,hj] using h
  · simpa [literalCrossMap320,hp,hj] using hX u
  · simpa [literalCrossMap320,hp,hj] using hasDerivAt_const (0:ℂ) (0:ℂ)

#print axioms physical_inverse_cross_jet386
end
end RectangularH3.FortyEight.SmallWide
