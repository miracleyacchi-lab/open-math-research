import FiveCorePhysicalCommonGeneric

namespace RectangularH3.FiveCorePoles.Cotangent
open MvPolynomial

/-- Zariski-dense actual prescriptions persist after imposing a
nonempty determinant open on the SAME source slots.
The conclusion is spelled as vanishing of every polynomial relation,
rather than existence of a solution for every exceptional target. -/
theorem dominant_slot_map_on_open {σ τ : Type*}
    (D : τ → MvPolynomial σ ℂ)
    (hD : Function.Surjective (fun z : σ → ℂ => fun i => eval z (D i)))
    (g : MvPolynomial σ ℂ) (hg : g ≠ 0) :
    ∀ p : MvPolynomial τ ℂ,
      (∀ z : σ → ℂ, eval z g ≠ 0 → eval (fun i => eval z (D i)) p = 0) → p = 0 := by
  intro p hp
  let q := eval₂Hom (C : ℂ →+* MvPolynomial σ ℂ) D p
  have hq (z : σ → ℂ) : eval z q = eval (fun i => eval z (D i)) p := by
    dsimp only [q]
    rw [map_eval₂Hom]
    have hcoef : (eval z).comp (C : ℂ →+* MvPolynomial σ ℂ) = RingHom.id ℂ := by
      ext c
      simp
    rw [hcoef]
    rfl
  have HI : Infinite ℂ := Infinite.of_injective (fun i : ℕ => (i : ℂ)) Nat.cast_injective
  have hzero : g*q = 0 := by
    apply MvPolynomial.funext
    intro z
    rw [map_mul,map_zero]
    by_cases Hz : eval z g = 0
    · rw [Hz,zero_mul]
    · rw [hq,hp z Hz,mul_zero]
  have hq0 : q = 0 := (mul_eq_zero.mp hzero).resolve_left hg
  apply MvPolynomial.funext
  intro y
  obtain ⟨z,rfl⟩ := hD y
  rw [← hq,hq0,map_zero,map_zero]

#print axioms dominant_slot_map_on_open
end RectangularH3.FiveCorePoles.Cotangent
