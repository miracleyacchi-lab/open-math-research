import EarlyCyclicHeads98

/-! A fixed physical middle tuple carries the entire pure head and ordinary
geometry for every raw third tuple, with arbitrary exterior middle minors
available simultaneously. -/
namespace RectangularH3.EarlyTransport46
open Packet Matrix
open Centered.AmbientCharge

set_option linter.style.haveILetI false in
theorem cyclic_fixed_pure_heads98 {a b c r : ℕ} (M : Fin a → ℕ)
    (roster : (Σ g, Fin (M g)) ≃ Fin r) (next : Equiv.Perm (Fin a))
    (noFix : ∀ g, next g ≠ g)
    (bm : ∀ g, M g ≤ b) (cap : ∀ g, b ≤ M g + M (next.symm g))
    (s d : Fin r → ℂ) (hs : Function.Injective s)
    (order : Fin r → ℕ) (hord : Function.Injective order) (V : ListOf r a) :
    ∃ (y : ListOf r b) (F : ∀ g, Matrix (Fin b) (Fin (b-M g)) ℂ),
      (∀ g, QuotientSplit (labelRows y (cyclicPivotLabel97 roster g)) (F g)) ∧
      (∀ g n (inc : Fin n ↪ Fin r), (∀ i j, cyclicPivotLabel97 roster g i ≠ inc j) →
        Spark (labelRows y inc * F g)) ∧
      (∀ g, Function.Surjective (fun B : Fin (M (next.symm g)) → ℂ =>
        vecMul B (labelRows y (cyclicPivotLabel97 roster (next.symm g)) * F g))) ∧
      (∀ z : ListOf r c,
        let A := coreSpace (cyclicPivotFirst97 roster) y z (cyclicPivotFull97 roster next)
          d order V
        (∀ g i w, box (axis g) (y (cyclicPivotLabel97 roster g i)) w ∈ A) ∧
        (∀ g i v, box (axis g) v (z (cyclicThirdLabel97 roster next g i)) ∈ A) ∧
        (∀ g j, box (axis g) (y j) (z j) ∈ A)) := by
  obtain ⟨y,F,hF,hspark,honto⟩ := cyclic_fixed_moment_exterior_spark98 M roster next noFix bm cap
  refine ⟨y,F,hF,hspark,honto,fun z => ?_⟩
  letI : Fintype (CyclicPivotIndex97 M) := inferInstanceAs
    (Fintype (Σ g : Fin a, Fin (M g) × Fin (M g)))
  obtain ⟨hown,htop,hord'⟩ := cyclic_front_heads98 roster next y z s hs F hF honto
  have hh := front_core (cyclicPivotFirst97 roster) y z (cyclicPivotFull97 roster next)
    d order V hord s (cyclicPivotPlan97 roster next s hs)
  exact ⟨fun g i w => hh (hown g i w),fun g i v => hh (htop g i v),fun g j => hh (hord' g j)⟩

#print axioms cyclic_fixed_pure_heads98
end RectangularH3.EarlyTransport46
