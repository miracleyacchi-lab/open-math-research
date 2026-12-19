import CoreFanWeightedShortRank424
import CoreFanWeightedBorderRead425

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial RectangularH3.Contact
open scoped Matrix TensorProduct BigOperators
noncomputable section
variable {a b c r : ℕ} {I J T : Type*} [Fintype I] [DecidableEq I] [Fintype J]
  [Fintype T] [DecidableEq T]

theorem fan_weighted_short_rank_actual_projection428
    (e : I ⊕ J ≃ Fiber293 a b c) (t : T ↪ Fin r)
    (hD : fanRawPolyDen307 (r:=r) e≠0) (hab : a≤b)
    (outside : Fin a ↪ {i : Fin r // i ∉ Set.range t})
    {C N : T → Type*}
    [∀ i, AddCommGroup (C i)] [∀ i, Module ℂ (C i)] [∀ i, FiniteDimensional ℂ (C i)]
    [∀ i, AddCommGroup (N i)] [∀ i, Module ℂ (N i)] :
    Generic (fun z : Arm293 a b c r ⊕ J → ℂ =>
      let m := literalMarkOf294 (z ∘ Sum.inl)
      let x := fun i => m.x (t i)
      let y := fun i => m.y (t i)
      let R := (rawRadialSpan313 (z ∘ Sum.inl)).comap (actualPairTensor423 a b).toLinearMap
      ∀ G : Module.Dual ℂ (Fin a × Fin b → ℂ), G≠0 →
        G∈(extendedContact308 Sum.inl (fanRawWord307 e) z).dualAnnihilator →
        (∀ i, G∈(range ((extendedPair308 (c:=c) Sum.inl (t i)).map (eval z)).mulVecLin).dualAnnihilator) →
        ∀ (W : ∀ i, C i →ₗ[ℂ] (Col302 a b c → ℂ))
          (U : ∀ i, C i →ₗ[ℂ] (Fin a → ℂ)) (V : ∀ i, C i →ₗ[ℂ] (Fin b → ℂ)),
          (∀ i u, ((extendedBorder308 Sum.inl (fanRawWord307 e) (t i)).map (eval z))*ᵥ W i u=0) →
          (∀ i u j, U i u j=W i u (.inl (.inl j))) →
          (∀ i u j, V i u j=W i u (.inl (.inr j))) →
          (∀ i, Function.Injective ((U i).prod (V i))) →
          LinearIndependent ℂ x → LinearIndependent ℂ y →
        ∀ (gx : T → Module.Dual ℂ (Fin a → ℂ)) (gy : T → Module.Dual ℂ (Fin b → ℂ)),
          (∀ i, gx i (x i)=1) → (∀ i, gy i (y i)=1) →
          (∀ i u, gx i (U i u)=0) → (∀ i u, gy i (V i u)=0) →
        ∀ (Q : ∀ i, (Fin b → ℂ) →ₗ[ℂ] N i),
          (∀ i, ker (Q i)=extendedLow309 Sum.inl (fanRawWord307 e) z (t i)) →
          (∀ i, LinearIndependent ℂ (fun j : {j : T // j≠i} => Q i (y j))) →
        ∀ D : Submodule ℂ (((Fin a → ℂ) ⊗[ℂ] (Fin b → ℂ)) ⧸ R),
          (∀ i u, R.mkQ (U i u ⊗ₜ[ℂ] y i + x i ⊗ₜ[ℂ] V i u)∈D) →
          (∑ i, finrank ℂ (C i)) ≤ finrank ℂ D) := by
  apply (fan_weighted_short_rank424 (C:=C) (N:=N) e t hD hab outside).mono
  intro z hz
  dsimp only at hz ⊢
  intro G hG hZ hZi W U V hW hU hV hP hX hY gx gy hgx hgy hxz hyz Q hQ hInd D hContact
  apply hz G hG hZ hZi W U V hW hU hV hP hX hY gx gy hgx hgy hxz hyz Q _ _ hInd D hContact
  · intro i
    apply mem_ker.mp
    rw [hQ i]
    exact fan_extended_low_own_radial309 Sum.inl (fanRawWord307 e) z (t i)
  · intro i u
    rw [show V i u = (fun j => W i u (.inl (.inr j))) from funext (hV i u)]
    exact fan_weighted_border_second425 Sum.inl (fanRawWord307 e) z (t i)
      (Q i) (hQ i) (W i u) (hW i u)

#print axioms fan_weighted_short_rank_actual_projection428
end
end RectangularH3.FortyEight.SmallWide
