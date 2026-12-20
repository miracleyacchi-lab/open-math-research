import FiveCoreOriginalCoreReserve
import FiveCoreThirdReserveSlots
import FiveCoreThreeSlotLeading

namespace RectangularH3.FiveCorePoles.Cotangent
open Matrix

/-- The exact FIVECORE-labelled THIRD/LOWDEFICIT input, not the
seven-row application. The same original physical quotient has full
core differential and first-three span. The common-leading receiver
can use any fixed lower term for each spare scalar product. -/
theorem third_fivecore_actual_reserve_input {a b E t : ℕ}
    (hH : 2*(b-5) < E-t) (hH' : E-t ≤ 3*(b-5))
    (hT : (a-thirdFiveCoreP t)*((b-5)/3) ≥ (a-1)*5-t) :
    ∃ (X : Fin (6*(b-5)-(E-t)) → Fin 6 → ℂ) (Y : Fin (6*(b-5)-(E-t)) → Fin (b-5) → ℂ)
      (P : Matrix (Fin (E-t)) (Fin 6 × Fin (b-5)) ℂ),
      Function.Injective (radialColumns X Y).mulVecLin ∧
      Function.Surjective P.mulVecLin ∧
      LinearMap.range (radialColumns X Y).mulVecLin = LinearMap.ker P.mulVecLin ∧
      Submodule.span ℂ (actualCoreMotions X Y P rosterSelected) = ⊤ ∧
      Function.Surjective (physicalFirstThreeRows P).mulVec ∧
      Nonempty (Fin ((a-1)*5-t) ↪ Fin (a-thirdFiveCoreP t) × Fin ((b-5)/3)) ∧
      (∀ A : Fin ((a-1)*5-t) → Matrix (Fin (E-t)) (Fin 3 × Fin (b-5)) ℂ,
        ∃ scale : ℂ, scale ≠ 0 ∧ ∀ s, Function.Surjective (scale • physicalFirstThreeRows P + A s).mulVec) := by
  obtain ⟨X,Y,P,hx,hy,hxy,_,hspan,hthree⟩ :=
    original_fivecore_core_reserve (Nat.le_of_lt hH) hH'
  exact ⟨X,Y,P,hx,hy,hxy,hspan,hthree,⟨thirdFiveCore_reserved_packets hT⟩,
    fun A => first_three_common_leading_scalar (physicalFirstThreeRows P) A hthree⟩

#print axioms third_fivecore_actual_reserve_input
end RectangularH3.FiveCorePoles.Cotangent
