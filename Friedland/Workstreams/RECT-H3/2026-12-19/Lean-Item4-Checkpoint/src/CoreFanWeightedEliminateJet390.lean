import CoreFanWeightedOutsideArc384
import CoreFanLiteralContactSum302

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Polynomial
open scoped Matrix Polynomial BigOperators
noncomputable section
variable {a b c r : ℕ} {J T L : Type*} [Fintype T] [Fintype L]
local notation "A" => Arm293 a b c r

theorem fan_weighted_eliminate_jet390
    (x : A ⊕ J → ℂ) (o : Fin r) (v : Fin b → ℂ)
    (B : Matrix L (Fin a × Fin b) ℂ[X])
    (G : Fin a × Fin b → ℂ[X]) (Gi : T → Fin a × Fin b → ℂ[X])
    (U : T → Fin a × Fin b → ℂ) (s : Fin r → ℂ)
    (hB : B *ᵥ G=0) (hBi : ∀ i, B *ᵥ Gi i=0)
    (hCommon : ∀ i, fanWeightedCoeff380 0 (Gi i)=fanWeightedCoeff380 0 G)
    (hT : ∀ i, U i∈range ((B.map (fun p => p.coeff 0)).transpose).mulVecLin)
    (hFix : ∀ i, Gi i ⬝ᵥ (Polynomial.C ∘ U i)=0)
    (hR : ∀ i, G ⬝ᵥ (fun p =>
      fanWeightedOutsideArc384 x o v (.inl (i,.inl p.1)) *
      fanWeightedOutsideArc384 x o v (.inl (i,.inr (.inl p.2))))=0)
    (hRelation : ∑ i, U i = ∑ i, s i • literalRadial302 (x ∘ Sum.inl) i)
    (hso : s o ≠ 0) :
    fanWeightedCoeff380 0 G ⬝ᵥ (fun p => x (.inl (o,.inl p.1))*v p.2)=0 := by
  let R (i : Fin r) (p : Fin a × Fin b) :=
    fanWeightedOutsideArc384 x o v (.inl (i,.inl p.1)) *
    fanWeightedOutsideArc384 x o v (.inl (i,.inr (.inl p.2)))
  have hR0 (i : Fin r) : fanWeightedCoeff380 0 (R i)=literalRadial302 (x ∘ Sum.inl) i := by
    funext p
    have hx := congrFun (fan_weighted_outside_arc_base384 x o v)
    simp only [R,fanWeightedCoeff380,Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_mul,
      hx,literalRadial302,literalMarkOf294,Function.comp_apply]
  have hR1 (i : Fin r) (hi : i≠o) : fanWeightedCoeff380 1 (R i)=0 := by
    funext p
    simpa only [fanWeightedCoeff380,R,Pi.zero_apply,hi,if_false] using fan_weighted_outside_arc_radial384 x o i v p
  have hR1o : fanWeightedCoeff380 1 (R o)=(fun p => x (.inl (o,.inl p.1))*v p.2) := by
    funext p
    simpa only [fanWeightedCoeff380,R,if_true] using fan_weighted_outside_arc_radial384 x o o v p
  have H := fan_weighted_moving_radial380 B G Gi R U s o hB hBi hCommon hT hFix hR hR1
    (by simpa only [hR0] using hRelation)
  rw [hR1o] at H
  exact (mul_eq_zero.mp H).resolve_left hso

#print axioms fan_weighted_eliminate_jet390
end
end RectangularH3.FortyEight.SmallWide
