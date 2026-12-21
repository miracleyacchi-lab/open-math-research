import CyclicTangentPackets2258

namespace RectangularH3.G29OneTarget

open scoped BigOperators

variable {a m : ℕ}

/-- The original (54) packet, evaluated on one coordinate of the receiver's
second-factor quotient and at one coordinate of its third factor. -/
theorem native_secant_packet_projected2258
    (f : Fin a) (s : Fin m → ℂ) (v : Fin m → Fin a → ℂ) (θ : ℂ)
    (u : Fin m) (w : Fin m → ℂ) (Y : Fin a → Fin m → ℂ) (Z : Fin a → ℂ)
    (hw : ∑ j, w j * Y f j = 0) (g : Fin a) :
    (∑ j, w j * (secantDirection2258 (fun h => if h = f then 1 else 0)
       s v θ j u g * Y g j * Z g)) =
      θ * (∑ j, w j * ((v j g - v u g) / (s j - s u)) * Y g j) * Z g := by
  have h₀ : (if g = f then 1 else 0 : ℂ) * (∑ j, w j * Y g j) * Z g = 0 := by
    by_cases h : g = f
    · subst g
      simp [hw]
    · simp [h]
  calc
    _ = (∑ j, ((if g = f then 1 else 0 : ℂ) * (w j * Y g j) * Z g +
        (θ * (w j * ((v j g - v u g) / (s j - s u)) * Y g j)) * Z g)) := by
          apply Finset.sum_congr rfl
          intro j _
          unfold secantDirection2258
          ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, h₀, zero_add,
        ← Finset.sum_mul, ← Finset.mul_sum]

#print axioms native_secant_packet_projected2258

end RectangularH3.G29OneTarget
