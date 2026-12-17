import EarlyCyclicMomentChart97

/-! One fixed physical middle tuple and quotient maps suffice for every
choice of exterior label subsets. The statement does not let receivers
specialize the middle rows independently. -/
namespace RectangularH3.EarlyTransport46
open Matrix
open Centered.AmbientCharge

theorem fixed_moment_exterior_spark98 {r b : ℕ} {A : Type*}
    (M : A → ℕ) (own : ∀ g, Fin (M g) ↪ Fin r) (bm : ∀ g, M g ≤ b) :
    ∃ (y : Fin r → Fin b → ℂ) (F : ∀ g, Matrix (Fin b) (Fin (b-M g)) ℂ),
      (∀ g, Packet.QuotientSplit (labelRows y (own g)) (F g)) ∧
      (∀ g n (inc : Fin n ↪ Fin r), (∀ i j, own g i ≠ inc j) →
        Packet.Spark (labelRows y inc * F g)) ∧
      (∀ g n (inc : Fin n ↪ Fin r), (∀ i j, own g i ≠ inc j) →
        b ≤ M g + n → Function.Surjective
          (fun B : Fin n → ℂ => vecMul B (labelRows y inc * F g))) := by
  classical
  let x : Fin r → ℂ := fun i => i.val
  have hx : Function.Injective x := fun i j h => Fin.ext (Nat.cast_injective h)
  choose F hF using fun g => moment_quotient_split97 x hx (own g) (bm g)
  refine ⟨momentFactors97 x,F,hF,?_,?_⟩
  · intro g n inc disj
    exact moment_projected_spark97 x hx (own g) inc disj (bm g) (F g) (hF g)
  · intro g n inc disj cap
    exact moment_full_pivot_onto97 x hx (own g) inc disj cap (F g) (hF g)

theorem cyclic_fixed_moment_exterior_spark98 {a b r : ℕ} (M : Fin a → ℕ)
    (roster : (Σ g, Fin (M g)) ≃ Fin r)
    (next : Equiv.Perm (Fin a)) (noFix : ∀ g, next g ≠ g)
    (bm : ∀ g, M g ≤ b) (cap : ∀ g, b ≤ M g + M (next.symm g)) :
    ∃ (y : Fin r → Fin b → ℂ) (F : ∀ g, Matrix (Fin b) (Fin (b-M g)) ℂ),
      (∀ g, Packet.QuotientSplit (labelRows y (cyclicPivotLabel97 roster g)) (F g)) ∧
      (∀ g n (inc : Fin n ↪ Fin r), (∀ i j, cyclicPivotLabel97 roster g i ≠ inc j) →
        Packet.Spark (labelRows y inc * F g)) ∧
      (∀ g, Function.Surjective (fun B : Fin (M (next.symm g)) → ℂ =>
        vecMul B (labelRows y (cyclicPivotLabel97 roster (next.symm g)) * F g))) := by
  obtain ⟨y,F,hF,hs,ho⟩ := fixed_moment_exterior_spark98 M (cyclicPivotLabel97 roster) bm
  refine ⟨y,F,hF,hs,fun g => ho g _ (cyclicPivotLabel97 roster (next.symm g)) ?_ (cap g)⟩
  intro i j h
  have he : g = next.symm g := congrArg Sigma.fst (roster.injective h)
  exact noFix g ((congrArg next he).trans (next.apply_symm_apply g))

#print axioms fixed_moment_exterior_spark98
#print axioms cyclic_fixed_moment_exterior_spark98
end RectangularH3.EarlyTransport46
