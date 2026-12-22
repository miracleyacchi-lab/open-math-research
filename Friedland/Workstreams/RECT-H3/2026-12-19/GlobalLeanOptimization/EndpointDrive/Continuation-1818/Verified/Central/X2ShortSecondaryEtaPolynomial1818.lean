import X2ShortSecondaryPhysicalRead1702

namespace RectangularH3.X2
open MvPolynomial
variable {K B E I J : Type*} [Field K] [Fintype B] [DecidableEq B]

/-- The §8.50 B numerator with the same η for both moving slopes and
velocity restoration. No extra fourth parameter is needed. The three
variables here are exactly (η, θ, ρ) of the original first table. -/
theorem short_secondary_eta_polynomial1818
    (D : LiteralDonor0134 K B E I J) (anchor shift : K)
    (h : E) (w : B→K) (ha : ∀ l : B, D.slope (.inl l) ≠ anchor) :
    ∃ (d : MvPolynomial (Fin 3) K) (M : I×J → MvPolynomial (Fin 3) K),
      eval 0 d ≠ 0 ∧
      (∀ i, eval 0 (M i) = eval 0 d * secondaryDifference0134 D anchor h w i) ∧
      ∀ (t : Fin 3→K), t 0 ≠ 0 → eval t d ≠ 0 → ∀ i,
        eval t (M i) = eval t d * (t 0 * ((∑ l,
          w l * ((0-(t 0)⁻¹)/(D.slope (.inl l)-(anchor+t 0*shift))) *
            D.y (.inl l) i.1) * D.z (.inr h) i.2)) := by
  let κ : Fin 3 → Fin 3 := fun k => if k=1 then 0 else k
  let q (l : B) : MvPolynomial (Fin 3) K :=
    C (D.slope (.inl l)-anchor) - X 1 * C shift
  let d := ∏ l,q l
  let M : I×J → MvPolynomial (Fin 3) K := fun i =>
    -(∑ l, C (w l * D.y (.inl l) i.1) * ∏ m ∈ Finset.univ.erase l, q m) * C (D.z (.inr h) i.2)
  have h := short_secondary_physical_read1702 D anchor shift h w ha
  change eval 0 d ≠ 0 ∧ _ at h
  have h00 : (0 : Fin 3→K) ∘ κ = 0 := rfl
  refine ⟨rename κ d, (fun i => rename κ (M i)),?_⟩
  rw [eval_rename,h00]
  refine ⟨h.1,?_,?_⟩
  · intro i
    rw [eval_rename,h00]
    exact h.2.1 i
  · intro t hη hd i
    rw [eval_rename] at hd ⊢
    rw [eval_rename]
    have ht0 : (t ∘ κ) 0 = t 0 := rfl
    have ht1 : (t ∘ κ) 1 = t 0 := rfl
    simpa only [ht0,ht1] using h.2.2 (t∘κ) (ht0.symm ▸ hη) hd i

#print axioms short_secondary_eta_polynomial1818
end RectangularH3.X2
