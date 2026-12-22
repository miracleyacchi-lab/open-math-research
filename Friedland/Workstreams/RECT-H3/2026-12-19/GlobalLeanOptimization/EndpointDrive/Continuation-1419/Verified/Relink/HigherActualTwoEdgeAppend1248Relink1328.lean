import HigherActualPureCoreAppend1159Relink1328

namespace RectangularH3.LowDeficit
open Module RectangularH3.FiveCorePoles.Cotangent

/-- The two original transitions for one further marked row at height three.
The middle and final row are literal, and every old kernel label survives. -/
theorem higher_actual_two_edge_append1248
    {I J Y W : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
    [AddCommGroup W] [Module ℂ W]
    (F : I → Y →ₗ[ℂ] W) (root left right : I)
    (A B : Module.End ℂ Y) (hA : A.charpoly.Separable) (hB : B.charpoly.Separable)
    (core : Basis J ℂ (LinearMap.ker (higherRowSum F)))
    (pure : ∀ j, ∃ (x : I → ℂ) (y : Y), (core j).val = thirdPureRow x y) :
    let Fmid : I ⊕ Unit → Y →ₗ[ℂ] W :=
      Sum.elim F (fun _ => F root + (F left).comp A)
    let Fend : (I ⊕ Unit) ⊕ Unit → Y →ₗ[ℂ] W :=
      Sum.elim Fmid (fun _ => F root + (F left).comp A + (F right).comp B)
    ∃ bank : Basis ((J ⊕ Fin (finrank ℂ Y)) ⊕ Fin (finrank ℂ Y)) ℂ
        (LinearMap.ker (higherRowSum Fend)),
      (∀ j, (bank (.inl (.inl j))).val =
        Sum.elim (Sum.elim (core j).val (fun _ => 0)) (fun _ => 0)) ∧
      (∀ j, ∃ (x : (I ⊕ Unit) ⊕ Unit → ℂ) (y : Y),
        (bank j).val = thirdPureRow x y) := by
  obtain ⟨M,hM,hPure⟩ := higher_actual_pure_core_append1159 F root left A hA core pure
  dsimp only at M hM hPure ⊢
  obtain ⟨N,hN,hPureN⟩ := higher_actual_pure_core_append1159
    (Sum.elim F (fun _ : Unit => F root + (F left).comp A))
    (.inr ()) (.inl right) B hB M hPure
  refine ⟨N,fun j => ?_,hPureN⟩
  exact (hN (.inl j)).trans (congrArg (fun f => Sum.elim f (fun (_ : Unit) => 0)) (hM j))

#print axioms higher_actual_two_edge_append1248
end RectangularH3.LowDeficit
