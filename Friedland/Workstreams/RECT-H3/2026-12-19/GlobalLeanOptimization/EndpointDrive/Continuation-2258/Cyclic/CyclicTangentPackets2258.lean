import CyclicTangentLiteral2258

namespace RectangularH3.G29OneTarget

open Matrix
open scoped BigOperators

variable {a b c r m : ℕ}

noncomputable def secantDirection2258 (next : Fin a → ℂ) (s : Fin m → ℂ) (v : Fin m → Fin a → ℂ)
    (θ : ℂ) (j u : Fin m) (h : Fin a) : ℂ :=
  next h + θ * ((v j h - v u h) / (s j - s u))

/-- Formula (54) before projection: every weighted packet is already in the
literal tangent range at the original location and the original labels.
The diagonal uses a first arm, not a secant with zero denominator. -/
theorem native_secant_packet_mem2258
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (p : Fin m → Fin r) (base next : Fin a → ℂ) (s : Fin m → ℂ)
    (v : Fin m → Fin a → ℂ) (δ θ : ℂ) (hδ : δ ≠ 0) (hs : Function.Injective s)
    (hx : ∀ j h, x (p j) h = base h + δ * (s j * next h + θ * v j h))
    (u : Fin m) (w : Fin m → ℂ) :
    (∑ j : Fin m, w j • pureCyclic2258 (secantDirection2258 next s v θ j u) (y (p j)) (z (p u))) ∈
      LinearMap.range (tangentMatrix x y z).mulVecLin := by
  let S := LinearMap.range (tangentMatrix x y z).mulVecLin
  apply S.sum_mem
  intro j _
  apply S.smul_mem
  by_cases h : j = u
  · subst j
    have he : secantDirection2258 next s v θ u u = next := by
      funext k
      simp [secantDirection2258]
    rw [he]
    exact first_arm_mem2258 x y z (p u) next
  · exact native_secant_col_mem2258 x y z (p j) (p u) base next (v j) (v u)
      δ θ (s j) (s u) hδ (sub_ne_zero.mpr (fun he => h (hs he))) (hx j) (hx u)

#print axioms native_secant_packet_mem2258

end RectangularH3.G29OneTarget
