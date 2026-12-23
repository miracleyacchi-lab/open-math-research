import EvenDivisorEq24Source1716
namespace RectangularH3.EvenDivisor
open scoped BigOperators
/-- Changing another s-plane's velocity does not change this literal
source equation. The comparison is on the same global dependency. -/
theorem physical_dependency_source_velocity1716 {a b c r m : ℕ}
    (J : Fin m ↪ Fin r) (t : Fin r → ℂ) (w : Fin m → ℂ) (e2 : Fin a → ℂ)
    (x p p' : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (i : Fin m) (lam : ℂ) (hAgree : ∀ j h, p (J j) h = p' (J j) h) :
    let W := Function.extend J w (fun _ => 0)
    let d := evenDivisorDependency1225 t W e2 y z (J i)
    (tangentMatrix (fun j h => x j h + lam * p j h) y z).mulVec d =
      (tangentMatrix (fun j h => x j h + lam * p' j h) y z).mulVec d := by
  classical
  dsimp only
  let W := Function.extend J w (fun _ => 0)
  funext ⟨u,v,k⟩
  rw [even_divisor_dependency_action1225,even_divisor_dependency_action1225]
  have hsum :
      (∑ j,evenDivisorDifferenceWeight1225 t W (J i) j *
        ((x j u + lam*p j u) - (x (J i) u + lam*p (J i) u)) * y j v) =
      ∑ j,evenDivisorDifferenceWeight1225 t W (J i) j *
        ((x j u + lam*p' j u) - (x (J i) u + lam*p' (J i) u)) * y j v := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : ∃ l, J l=j
    · obtain ⟨l,rfl⟩ := hj
      rw [hAgree l u,hAgree i u]
    · have hW : W j = 0 := Function.extend_apply' _ _ _ hj
      simp [evenDivisorDifferenceWeight1225,hW]
  exact congrArg (fun z' => (W (J i)*e2 u*y (J i) v+z')*z (J i) k) hsum
end RectangularH3.EvenDivisor
