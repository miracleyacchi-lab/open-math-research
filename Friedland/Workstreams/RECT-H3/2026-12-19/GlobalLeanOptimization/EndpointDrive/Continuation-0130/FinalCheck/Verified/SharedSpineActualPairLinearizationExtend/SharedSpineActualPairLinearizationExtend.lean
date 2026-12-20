import SharedSpineNativeNormalReverse
import SharedSpineContactCancel

namespace RectangularH3.SharedSpine.Literal
open Module LinearMap

/-- The actual linearized pair equation on the chosen zero-coordinate
chart gives the entire raw pair equation: both omitted scaling
directions vanish by the original radial and normal rows. -/
theorem actual_pair_linearization_extend_zero_chart {a b : ℕ}
    (x : Fin a → ℂ) (y : Fin b → ℂ) (p : Fin a) (q : Fin b)
    (hx : x p ≠ 0) (hy : y q ≠ 0)
    (F G : Dual ℂ (Pair a b)) (η : Vel a b)
    (hF : ∀ τ : Vel a b, F (pairD x τ.1 y τ.2) = 0)
    (hG : G (radial x y) = 0)
    (hU : ∀ τ : rawPairZeroChart p q,
      G (pairD x τ.val.1 y τ.val.2) + F (pairD η.1 τ.val.1 η.2 τ.val.2) = 0)
    (τ : Vel a b) :
    G (pairD x τ.1 y τ.2) + F (pairD η.1 τ.1 η.2 τ.2) = 0 := by
  let α := τ.1 p / x p
  let β := τ.2 q / y q
  let τ₀ : Vel a b := ⟨chartVelocity x τ.1 p, chartVelocity y τ.2 q⟩
  have hτ₀ : τ₀ ∈ rawPairZeroChart p q := ⟨chartVelocity_pivot _ _ _ hx,chartVelocity_pivot _ _ _ hy⟩
  let L := G.comp (pairDLinear x y) + hessianForm F η
  have h0 : L τ₀ = 0 := hU ⟨τ₀,hτ₀⟩
  have h1 : L (x,0) = 0 := by
    change G (pairD x x y 0) + F (pairD η.1 x η.2 0) = 0
    have hp : pairD x x y 0 = radial x y := by
      funext i j
      simp [pairD,radial]
    have hh : pairD η.1 x η.2 0 = pairD x 0 y η.2 := by
      funext i j
      simp [pairD]
    rw [hp,hG,hh,hF (0,η.2),add_zero]
  have h2 : L (0,y) = 0 := by
    change G (pairD x 0 y y) + F (pairD η.1 0 η.2 y) = 0
    have hp : pairD x 0 y y = radial x y := by
      funext i j
      simp [pairD,radial]
    have hh : pairD η.1 0 η.2 y = pairD x η.1 y 0 := by
      funext i j
      simp [pairD]
    rw [hp,hG,hh,hF (η.1,0),add_zero]
  have hτ : τ = τ₀ + α • (x,0) + β • (0,y) := by
    apply Prod.ext
    · funext i
      change τ.1 i = τ.1 i - α*x i + α*x i + β*0
      ring
    · funext j
      change τ.2 j = τ.2 j - β*y j + α*0 + β*y j
      ring
  change L τ = 0
  rw [hτ,map_add,map_add,map_smul,map_smul,h0,h1,h2,smul_zero,smul_zero,add_zero,add_zero]

#print axioms actual_pair_linearization_extend_zero_chart
end RectangularH3.SharedSpine.Literal
